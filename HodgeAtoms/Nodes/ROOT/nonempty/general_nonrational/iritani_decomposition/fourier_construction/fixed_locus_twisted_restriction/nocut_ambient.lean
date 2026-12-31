module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.compatible_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_two_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pulled_source
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- Project the stable-map obstruction triangle after changing presentations.
The two retracts act on the actual ambient resolutions. The condition on
the connecting map is imposed before descent to the ordering chart. -/
theorem bigJFixed_nocut_ambient
    {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : StackInGroupoids.Hom X B} {f : StackInGroupoids.Hom Y B}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨B,h⟩)
    (τ : StackInGroupoids.Hom Y X)
    {p : StackInGroupoids.Hom X (schemeStack S)} (hp : p = g.vcomp h)
    (R : RelativePerfectObstructionTheory g hX hB)
    (J : RelativeDmCotangentPresentation p)
    (U : StackCotangentTransitivityForComposite g h hX hB hS R.presentation (hp ▸ J))
    (A : StableMapAbsoluteObstructionTheory g h p hp hX hB hS R J U)
    (hj : J.base = schemeStackSmoothAtlas S)
    {M : DerivedCategory (DifferentialStackModules X)}
    (hm : PerfectAmplitudeComplex X hX M)
    (e : M ≅ A.homotopyFiber.fiber)
    (r : M ⟶ J.cotangentObject hX hS)
    (hr : HEq r (e.hom ≫ A.morphism))
    (c : (τ ≫ g : Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f ≫ 𝟙 B.toSchPseudofunctor)
    (w : (τ ≫ p : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      (f.vcomp h) ≫ 𝟙 (schemeStack S).toSchPseudofunctor) :
    let H := dmStackDerivedPullback τ hX hY
    let o := H.map (e.hom ≫ A.homotopyFiber.inclusion)
    let b := H.map R.morphism ≫ H.map U.transitivity
    let T := (hp ▸ J : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS
    ∀ {D E : DerivedCategory (DifferentialStackModules Y)}
      (P : Retract D (H.obj M)) (L : Retract E (H.obj (DerivedCategory.Q.obj R.resolution)))
      (_ : o ≫ L.r ≫ L.i = P.r ≫ P.i ≫ o)
      (_ : ∀ (j : H.obj (U.pullback⟦(1 : ℤ)⟧) ⟶ (H.obj M)⟦(1 : ℤ)⟧)
        (i : H.obj (T⟦(1 : ℤ)⟧) ≅ (H.obj T)⟦(1 : ℤ)⟧),
        Triangle.mk o b j ∈ distTriang _ →
        j ≫ (H.map (e.hom ≫ A.morphism))⟦(1 : ℤ)⟧' = H.map U.middle ≫ i.hom →
        L.r ≫ L.i ≫ b = b → j ≫ (P.r ≫ P.i)⟦(1 : ℤ)⟧' = j),
    ∃ (F : RelativeDmCotangentPresentation f) (K : RelativeDmCotangentPresentation (f.vcomp h))
      (V : StackCotangentTransitivityForComposite f h hY hB hS F K),
      K.base = schemeStackSmoothAtlas S ∧
      ∀ ψ : E ⟶ F.cotangentObject hY hB,
      H.map R.morphism ≫ (RelativeDmCotangentDescent hX hY hB hB g f τ (𝟙 _) c R.presentation F).val =
        L.r ≫ ψ →
      ∃ δ : V.pullback⟦(1 : ℤ)⟧ ⟶ D⟦(1 : ℤ)⟧,
        Triangle.mk (P.i ≫ o ≫ L.r) (ψ ≫ V.transitivity) δ ∈ distTriang _ := by
  intro H o b T D E P L ha hc
  obtain ⟨F,K,V,hk,_,δ,tri,_⟩ := bigJFixed_arm_source h hX hY hB hS hs τ hp R J U A hj hm e r hr c w
  refine ⟨F,K,V,hk,fun ψ hψ => ⟨δ ≫ P.r⟦(1 : ℤ)⟧',?_⟩⟩
  obtain ⟨j,hu,_,i,hi⟩ := bigJFixed_pulled_source A e (e.hom ≫ A.morphism) rfl hY τ
  exact bigJFixed_nocut_transport tri hu P L ha (fun hb => by
    rw [← Functor.map_comp]; exact hc j i hu hi hb) ψ hψ

end HodgeAtoms.Stack
