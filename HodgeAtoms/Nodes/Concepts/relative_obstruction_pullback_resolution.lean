module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree

public section

set_option autoImplicit false

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- The derived pullback of the resolution of a relative perfect obstruction theory is
represented, along any morphism of Deligne–Mumford stacks, by a two-term complex of finite
locally free sheaves with the same ranks as the original resolution. -/
@[blueprint "relative_obstruction_pullback_resolution"]
theorem RelativePerfectObstructionTheory.exists_pulledBackResolution
    {X B X' : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X B}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory p hX hB)
    (g : StackInGroupoids.Hom X' X) :
    ∃ (R' : CochainComplex (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))) ℤ)
      (_ : R'.IsStrictlyGE (-1)) (_ : R'.IsStrictlyLE 0)
      (_ : SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))
        (R'.X (-1)))
      (_ : SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))
        (R'.X 0))
      (_comparison : (dmStackDerivedPullback g hX hX').obj
        (DerivedCategory.Q.obj E.resolution) ≅ DerivedCategory.Q.obj R'),
      ∀ r₁ r₀ : ℕ, E.HasRanks r₁ r₀ →
        EtaleModuleHasRank
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X').inv).obj
            (R'.X (-1))) r₁ ∧
        EtaleModuleHasRank
          ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X').inv).obj
            (R'.X 0)) r₀ := by
  let φ := inducedEtaleRingedToposMorphism g hX hX'
  let P := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing X'.toSchPseudofunctor) φ
  have : P.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ).choose
  have := E.boundedBelow
  have := E.boundedAbove
  have : Limits.HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  letI := instHasSheafifyType (etaleTopology X.toSchPseudofunctor)
  letI := instHasSheafifyType (etaleTopology X'.toSchPseudofunctor)
  have hCmp : IsIso ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor) φ).app E.resolution) := by
    refine boundedFiniteLocallyFreeCochainComparisonIso.{u + 1} _ _ _ _ (-1) 0 ?_ ?_
    · rintro n (hn | hn)
      · exact E.resolution.isZero_of_isStrictlyGE (-1) n hn
      · exact E.resolution.isZero_of_isStrictlyLE 0 n hn
    · intro n h₁ h₂
      obtain rfl | rfl : n = -1 ∨ n = 0 := by omega
      · exact E.finiteLocallyFreeMinusOne
      · exact E.finiteLocallyFreeZero
  refine ⟨(P.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (CochainComplex.isStrictlyGE_iff _ (-1)).2 fun i hi =>
      P.map_isZero (E.resolution.isZero_of_isStrictlyGE (-1) i hi)
  · exact (CochainComplex.isStrictlyLE_iff _ 0).2 fun i hi =>
      P.map_isZero (E.resolution.isZero_of_isStrictlyLE 0 i hi)
  · exact modulePullback_preserves_isFiniteLocallyFree φ E.finiteLocallyFreeMinusOne
  · exact modulePullback_preserves_isFiniteLocallyFree φ E.finiteLocallyFreeZero
  · exact @asIso _ _ _ _ ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor) φ).app E.resolution) hCmp
  · intro r₁ r₀ h
    exact ⟨etaleModuleHasRank_modulePullback hX hX' g _ r₁ h.1,
      etaleModuleHasRank_modulePullback hX hX' g _ r₀ h.2⟩

end HodgeAtoms.Stack
