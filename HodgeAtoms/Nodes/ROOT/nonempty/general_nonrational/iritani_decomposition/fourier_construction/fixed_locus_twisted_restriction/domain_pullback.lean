module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.compatible_source
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_amplitude
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
public section
open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

/-- For the stable-map obstruction triangle, invariance on the first cotangent map
and on the relative boundary implies invariance of the absolute boundary. -/
theorem bigJFixed_domain_pullback
    {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : StackInGroupoids.Hom X B}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨B,h⟩)
    (τ : StackInGroupoids.Hom Y X)
    {p : StackInGroupoids.Hom X (schemeStack S)} (hp : p = g.vcomp h)
    (R : RelativePerfectObstructionTheory g hX hB)
    (J : RelativeDmCotangentPresentation p)
    (U : StackCotangentTransitivityForComposite g h hX hB hS R.presentation (hp ▸ J))
    (A : StableMapAbsoluteObstructionTheory g h p hp hX hB hS R J U)
    {M : DerivedCategory (DifferentialStackModules X)}
    (hm : PerfectAmplitudeComplex X hX M)
    (e : M ≅ A.homotopyFiber.fiber) :
    let H := dmStackDerivedPullback τ hX hY
    let o := H.map (e.hom ≫ A.homotopyFiber.inclusion)
    let b := H.map R.morphism ≫ H.map U.transitivity
    let T := (hp ▸ J : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS
    ∀ {D E : DerivedCategory (DifferentialStackModules Y)}
      (P : Retract D (H.obj M)) (L : Retract E (H.obj (DerivedCategory.Q.obj R.resolution)))
      (_ : o ≫ L.r ≫ L.i = P.r ≫ P.i ≫ o)
      (d : H.obj M ⟶ H.obj M) (_ : P.i ≫ d = 0) (_ : IsIso (d + P.r ≫ P.i))
      (k : H.obj T ⟶ H.obj T)
      (_ : d ≫ H.map (e.hom ≫ A.morphism) = H.map (e.hom ≫ A.morphism) ≫ k)
      (_ : H.map U.first ≫ k = 0)
      (j : H.obj (U.pullback⟦(1 : ℤ)⟧) ⟶ (H.obj M)⟦(1 : ℤ)⟧),
      Triangle.mk o b j ∈ distTriang _ →
      L.r ≫ L.i ≫ b = b → j ≫ (P.r ≫ P.i)⟦(1 : ℤ)⟧' = j := by
  intro H o b T D E P L ha d hi hd k he hk j ht hb
  obtain ⟨⟨sh,tr⟩,le⟩ := dmStackDerivedPullback_isTriangulated_isLE τ hX hY
  let : H.CommShift ℤ := sh
  let : H.IsTriangulated := tr
  obtain ⟨tri,_,hj⟩ := bigJFixed_source_triangle A e _ rfl
  have hb' : b = H.map (R.morphism ≫ U.transitivity) := (H.map_comp _ _).symm
  rw [hb'] at ht hb
  refine bigJFixed_domain_shift H tri (e.hom ≫ A.morphism) U.first (hj.trans U.middle_eq)
    ?_ ?_ P L ha d hi hd k he hk j ht hb
  · have hu := bigJFixed_domain_amplitude hX hB hS g h _ _ U hs
    have hv := perfectAmplitudeComplex_dmPullback τ hX hY hu
    rw [DerivedCategory.isGE_iff]
    intro n hn
    exact (perfectAmplitudeComplex_qc_bounded hY _ hv).2 n (by omega) (by omega)
  · have h₁ := perfectAmplitudeComplex_isLE_zero hX M hm
    have h₂ : T.IsLE 0 := relativeDmCotangent_isLE _ hX hS
    intro n hn
    rcases hn.eq_or_lt with rfl|hn
    · apply isIso_homologyFunctor_zero_dmStackDerivedPullback_map τ hX hY h₁ h₂
      have := A.isoH0
      rw [Functor.map_comp]
      infer_instance
    · exact isIso_of_source_target_iso_zero _
        (isZero_of_isLE _ 0 n hn (hX := le 0 M h₁)).isoZero
        (isZero_of_isLE _ 0 n hn (hX := le 0 T h₂)).isoZero

end HodgeAtoms.Stack
