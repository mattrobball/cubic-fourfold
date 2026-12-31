module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
import all HodgeAtoms.Nodes.def.iritani.borel_marking_symmetry.value_perm.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.single_cycle.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.commutation_heq_lemmas
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
import all HodgeAtoms.Nodes.«def».chow.stack_chow_group

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack _root_.AlgebraicGeometry
open scoped Classical

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The mixed integral applied to a cycle is the virtual Borel pushforward
of its evaluation cycle with the insertion cup product. -/
private theorem mixed_integral_apply_aux {n s : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage PUnit.{1} n s (2 * s) Y B)
    (x : Fin n → OrdinaryCohomologyRing Y ℂ) (t : ℕ)
    (z : rationalChowGroup (D.M PUnit.unit).X (t : ℤ)) :
    letI : T2Space B := D.hausdorff
    letI : ChartedSpace (Fin (2 * s) → ℝ) B := D.charts
    letI : CompactSpace B := D.compact
    letI : AlgebraicGeometry.IsIntegral D.P.left := D.integral
    letI : IsLocallyNoetherian D.P.left := D.noetherian
    letI : IsProjective D.P.hom := D.projective
    letI : LocallyOfFiniteType (D.P.left ↘ Spec (CommRingCat.of ℂ)) := D.finiteType
    bigJFixed_mixed_integral D x t z =
      cohomologyInvTotal (virtualBorelPushforward ℂ (2 * s) (2 * t) D.orientation D.p
        (qToCHomology _ _ (projectiveCycleClass D.P (t : ℤ)
          (((exists_addEquiv_chowGroup_schemeStack ℂ D.P.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
            (chowProperPushforward ℂ (t : ℤ) (D.hM PUnit.unit) D.hP (D.ev PUnit.unit) (D.proper PUnit.unit) z))))
        (externalCupProduct ℂ n D.pr x)) := by
  simp only [bigJFixed_mixed_integral, LinearMap.comp_apply]
  rfl

/-- Reindexing along a degree equality is transport along the same equality. -/
private theorem reindex_eq_cast {X : StackInGroupoids.{0}} {m n : ℤ} (h : m = n)
    (y : rationalChowGroup X m) :
    rationalChowReindex h y = h ▸ y := by
  subst h
  exact rationalChowReindex_rfl y

/-- The mixed integral of a reindexed capped stage cycle is the finite
Borel descendant coefficient. -/
theorem bigJFixed_mixed_integral_capped {n s : ℕ} {Y B : TopCat}
    {D0 : Type*} [Zero D0]
    (d : D0) (hsnot : ¬ (d = 0 ∧ n < 3))
    (D : FiniteBorelDescendantStage PUnit.{1} n s (2 * s) Y B)
    [AlgebraicGeometry.IsIntegral D.P.left] [IsLocallyNoetherian D.P.left]
    [IsProjective D.P.hom] [LocallyOfFiniteType (D.P.left ↘ Spec (CommRingCat.of ℂ))]
    (x : Fin n → OrdinaryCohomologyRing Y ℂ) (k : Fin n → ℕ) (r : ℕ)
    (hrw : (stageCappedCycle D PUnit.unit k).1 = (r : ℤ)) :
    bigJFixed_mixed_integral D x r (rationalChowReindex hrw (stageCappedCycle D PUnit.unit k).2) =
      cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
        (fun _ => d) (fun _ => True) (by intro u; simp) (D.reindex Subtype.val) x k) := by
  letI := D.hausdorff
  letI := D.charts
  letI := D.compact
  letI := D.integral
  letI := D.noetherian
  letI := D.projective
  letI := D.finiteType
  have hcl : projectiveCycleClass D.P (r : ℤ)
        (((exists_addEquiv_chowGroup_schemeStack ℂ D.P.left (r : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
          (chowProperPushforward ℂ (r : ℤ) (D.hM PUnit.unit) D.hP (D.ev PUnit.unit) (D.proper PUnit.unit)
            (rationalChowReindex hrw (stageCappedCycle D PUnit.unit k).2))) =
      stageEvaluationCycle D PUnit.unit k r hrw := by
    unfold stageEvaluationCycle
    congr 1
    congr 1
    congr 1
    exact reindex_eq_cast hrw _
  rw [mixed_integral_apply_aux D x r (rationalChowReindex hrw (stageCappedCycle D PUnit.unit k).2), hcl]
  exact congrArg cohomologyInvTotal
    (finiteBorelDescendantCoefficient_eq_stageEvaluationCycle d hsnot D x k r hrw).symm

end HodgeAtoms
