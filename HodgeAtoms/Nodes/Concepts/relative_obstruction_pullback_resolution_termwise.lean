module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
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
locally free sheaves with the same ranks as the original resolution, and it comes with a
termwise isomorphism from the pulled-back resolution whose image in the derived category is
the cochain pullback comparison. -/
@[blueprint "relative_obstruction_pullback_resolution_termwise"]
theorem RelativePerfectObstructionTheory.exists_pulledBackResolution_termwise
    {X B X' : StackInGroupoids.{u}} {p : StackInGroupoids.Hom X B}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory p hX hB)
    (g : StackInGroupoids.Hom X' X) :
    let F := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hX')
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hX')).choose
    ∃ (R' : CochainComplex (SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))) ℤ)
      (_ : R'.IsStrictlyGE (-1)) (_ : R'.IsStrictlyLE 0)
      (_ : SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))
        (R'.X (-1)))
      (_ : SheafOfModules.isFiniteLocallyFree
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))
        (R'.X 0))
      (eTerm : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅ R')
      (comparison : (dmStackDerivedPullback g hX hX').obj
        (DerivedCategory.Q.obj E.resolution) ≅ DerivedCategory.Q.obj R'),
      (Sheaf.ringedToposPullbackCochainComparison
          (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing X'.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism g hX hX')).app E.resolution ≫
          DerivedCategory.Q.map eTerm.hom = comparison.hom ∧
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
  let Rterm := (P.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution
  refine ⟨Rterm, ?_, ?_, ?_, ?_, Iso.refl Rterm, ?_, ?_, ?_⟩
  · exact (CochainComplex.isStrictlyGE_iff _ (-1)).2 fun i hi =>
      P.map_isZero (E.resolution.isZero_of_isStrictlyGE (-1) i hi)
  · exact (CochainComplex.isStrictlyLE_iff _ 0).2 fun i hi =>
      P.map_isZero (E.resolution.isZero_of_isStrictlyLE 0 i hi)
  · exact modulePullback_preserves_isFiniteLocallyFree φ E.finiteLocallyFreeMinusOne
  · exact modulePullback_preserves_isFiniteLocallyFree φ E.finiteLocallyFreeZero
  · exact @asIso _ _ _ _ ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor) φ).app E.resolution) hCmp
  · change ((Sheaf.ringedToposPullbackCochainComparison
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor) φ).app E.resolution) ≫
        DerivedCategory.Q.map (𝟙 Rterm) =
      ((Sheaf.ringedToposPullbackCochainComparison
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor) φ).app E.resolution)
    have hmap : DerivedCategory.Q.map (𝟙 Rterm) =
        𝟙 (DerivedCategory.Q.obj Rterm) :=
      CategoryTheory.Functor.map_id DerivedCategory.Q Rterm
    exact (congrArg (fun g => ((Sheaf.ringedToposPullbackCochainComparison
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing X'.toSchPseudofunctor) φ).app E.resolution) ≫ g) hmap).trans
      (Category.comp_id _)
  · intro r₁ r₀ h
    exact ⟨etaleModuleHasRank_modulePullback hX hX' g _ r₁ h.1,
      etaleModuleHasRank_modulePullback hX hX' g _ r₀ h.2⟩

end HodgeAtoms.Stack
