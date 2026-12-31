module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.compatible_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_two_term
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
/-- Restrict the actual absolute obstruction theory of stable maps
to an arm or a matching chart, retaining its projection to the relative
theory and both squares of the obstruction triangle. -/
theorem bigJFixed_arm_source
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
    ∃ (F : RelativeDmCotangentPresentation f) (K : RelativeDmCotangentPresentation (f.vcomp h))
      (V : StackCotangentTransitivityForComposite f h hY hB hS F K),
      K.base = schemeStackSmoothAtlas S ∧
      let α := H.map R.morphism ≫
        (RelativeDmCotangentDescent hX hY hB hB g f τ (𝟙 _) c R.presentation F).val
      let φ := H.map r ≫ (RelativeDmCotangentDescent hX hY hS hS p (f.vcomp h) τ (𝟙 _) w J K).val
      o ≫ α = φ ≫ relativeDmCotangentChangeBaseMap h _ V.chartComparison hY hB hS ∧
      ∃ j : V.pullback⟦(1 : ℤ)⟧ ⟶ (H.obj M)⟦(1 : ℤ)⟧,
        Triangle.mk o (α ≫ V.transitivity) j ∈ distTriang _ ∧
        j ≫ φ⟦(1 : ℤ)⟧' = V.middle := by
  subst p
  have hn := perfectAmplitudeComplex_of_twoTerm hX R.resolution R.boundedBelow R.boundedAbove
    (by rintro n (rfl|rfl); exact R.finiteLocallyFreeMinusOne; exact R.finiteLocallyFreeZero)
  obtain ⟨ht,hi,hv⟩ := bigJFixed_source_triangle A e r (eq_of_heq hr)
  obtain ⟨F,K,V,hk,sq,j,tri,hj'⟩ := bigJFixed_compatible_source h hX hY hB hS hs τ
    U hj c w hm hn r R.morphism _ _ ht (hv.trans U.middle_eq)
  refine ⟨F,K,V,hk,?_,j,tri,hj'.trans V.middle_eq.symm⟩
  rw [← Category.assoc, ← Functor.map_comp, ← hi, Functor.map_comp, Category.assoc, sq,
    Category.assoc]

end HodgeAtoms.Stack
