module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_chart_cover_dense
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_chart_pullback_covering
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- For an algebraic space V, the functor forgetting the stored scheme chart from a scheme-chart object of (h_V)_et exhibits a dense subsite. The source has the scheme-object étale topology and the target has the étale topology of (h_V)_et. -/
@[blueprint "etale_scheme_chart_dense_subsite"]
theorem schemeChartsDense (V : AlgSpace.{u}) :
    let A := (ofAlgSpace V).toSchPseudofunctor
    (inducedFunctor (fun Q : SchemeChartEtaleObjectData A => Q.object)).IsDenseSubsite
      (schemeObjectSite A) (etaleTopology A) := by
  dsimp only
  let A := (ofAlgSpace V).toSchPseudofunctor
  let F := inducedFunctor (fun Q : SchemeChartEtaleObjectData A => Q.object)
  have : (etalePrecoverage A).HasIsos := etalePrecoverage_hasIsos A
  have : (etalePrecoverage A).IsStableUnderBaseChange := etalePrecoverage_stableBaseChange A
  have : (etalePrecoverage A).IsStableUnderComposition := etalePrecoverage_stableComposition A
  have : (etalePrecoverage A).HasPullbacks := etalePrecoverage_hasPullbacks A
  have : F.IsCoverDense (etaleTopology A) := schemeChart_coverDense A
  have hJ : schemeObjectSite A = F.restrictedTopology (etaleTopology A) := by
    refine le_antisymm
      (Precoverage.toGrothendieck_comap_le_restrictedTopology (F := F) (etalePrecoverage A)) ?_
    intro S T hT
    rw [Functor.mem_restrictedTopology_iff, etaleTopology,
      Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition] at hT
    obtain ⟨R, hR, hRT⟩ := hT
    obtain ⟨Q, hQ, hQR⟩ := schemeChart_pullbackCovering A hR
    refine GrothendieckTopology.superset_covering (S := Sieve.generate Q) _ ?_ ?_
    · rw [← Sieve.functorPullback_functorPushforward_eq (F := F) (S := T),
        ← Sieve.functorPushforward_le_iff_le_functorPullback,
        ← Sieve.generate_map_eq_functorPushforward]
      exact le_trans ((Sieve.generate_le_iff _ _).2 hQR) ((Sieve.generate_le_iff _ _).2 hRT)
    · exact Precoverage.generate_mem_toGrothendieck hQ
  change F.IsDenseSubsite (schemeObjectSite A) (etaleTopology A)
  rw [hJ]
  infer_instance

end HodgeAtoms.Stack
