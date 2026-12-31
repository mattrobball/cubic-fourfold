module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory

/-- A covering sieve of the small étale site of a chart pushes forward to a covering sieve
in the localized site over that chart. -/
@[blueprint "etale_slice_forward_pushforward_preserves_covering"]
theorem sliceChartForwardPushforward_preservesCovering {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    ∀ {Q : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor}
      {S : CategoryTheory.Sieve Q},
      S ∈ etaleTopology (ofAlgSpace U.V).toSchPseudofunctor _ →
        S.functorPushforward (sliceChartFunctor hX U) ∈
          ((etaleTopology X.toSchPseudofunctor).over U) _ := by
  intro Q S hS
  let A := (ofAlgSpace U.V).toSchPseudofunctor
  let F := sliceChartFunctor hX U
  let H := F ⋙ Over.forget U
  have : (etalePrecoverage A).HasIsos := etalePrecoverage_hasIsos A
  have : (etalePrecoverage A).IsStableUnderBaseChange := etalePrecoverage_stableBaseChange A
  have : (etalePrecoverage A).IsStableUnderComposition := etalePrecoverage_stableComposition A
  have : (etalePrecoverage A).HasPullbacks := etalePrecoverage_hasPullbacks A
  rw [etaleTopology, Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hS
  obtain ⟨R, hR, hRS⟩ := hS
  change (∀ ⦃W : AlgebraicSpaceEtaleObject A⦄ (f : W ⟶ Q), R f →
      IsEtaleSpaceHom (EtaleSiteHom.φ f)) ∧
    (∀ x : Points Q.V.obj, ∃ (W : AlgebraicSpaceEtaleObject A) (f : W ⟶ Q), R f ∧
      ∃ y : Points W.V.obj, Points.map (EtaleSiteHom.φ f).hom y = x) at hR
  have hRmap : R.map H ∈ etalePrecoverage X.toSchPseudofunctor (H.obj Q) := by
    constructor
    · intro W f _
      exact etaleSiteHom_isEtale X hX f
    · intro x
      obtain ⟨W, f, hf, y, hy⟩ := hR.2 x
      refine ⟨H.obj W, H.map f, Presieve.map_map hf, y, ?_⟩
      change Points.map (EtaleSiteHom.φ f).hom y = x
      exact hy
  have hgen : Sieve.generate (R.map H) ∈ etaleTopology X.toSchPseudofunctor (H.obj Q) :=
    Precoverage.generate_mem_toGrothendieck hRmap
  rw [GrothendieckTopology.mem_over_iff]
  change Sieve.overEquiv (F.obj Q) (S.functorPushforward F) ∈
    etaleTopology X.toSchPseudofunctor (H.obj Q)
  have hEq : Sieve.overEquiv (F.obj Q) (S.functorPushforward F) =
      S.functorPushforward H := by
    change (S.functorPushforward F).functorPushforward (Over.forget U) =
      S.functorPushforward (F ⋙ Over.forget U)
    rw [← Sieve.functorPushforward_comp]
  rw [hEq]
  refine GrothendieckTopology.superset_covering (S := Sieve.generate (R.map H)) _ ?_ hgen
  rw [Sieve.generate_map_eq_functorPushforward]
  exact Sieve.functorPushforward_monotone _ _ ((Sieve.generate_le_iff _ _).2 hRS)

end HodgeAtoms.Stack
