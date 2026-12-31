module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.point_eval_cycle_augmentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.unit_zero_pairing_augmentation
public import Hironaka.Scheme.BlowUp.ExceptionalSetSmooth
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.evaluationCycleClass.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import Mathlib.Topology.List
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.cohomology_cup_algebra

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms

local notation "SeparatedDM(" X ")" =>
  (IsDeligneMumford (StackOver.X X) ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
    dmFiniteTypeProperStacks.IsFiniteTypeStack X)

local notation "Cell(" X "," Z ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor X) (G := StackInGroupoids.toSchPseudofunctor Z)) f g

/-- For the one-point target, the degree-zero three-point correlator of units is `1`. -/
@[blueprint "degree_zero_point_unit_correlator"]
theorem degreeZero_point_unitCorrelator (Y : SmoothProjectiveComplexVariety) :
    let TY := TopCat.of (ComplexPoint Y.over)
    IsIso Y.structureMap →
      letI := singularCohomologyGSemiring TY ℂ
      primaryCorrelator Y 3 0 (fun _ => 1) = 1 := by
  intro TY hIso
  have hdim : gwVirtualDimension Y 3 0 = 0 := by
    haveI : IsIso Y.structureMap := hIso
    have hoi : IsOpenImmersion Y.structureMap :=
      ((isIso_iff_isOpenImmersion_and_surjective Y.structureMap).mp hIso).1
    haveI : SmoothOfRelativeDimension 0 Y.structureMap := inferInstance
    have hd0 : (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose = 0 := by
      haveI : SmoothOfRelativeDimension
          (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose Y.structureMap :=
        (Smooth.exists_smoothOfRelativeDimension Y.structureMap).choose_spec
      exact SmoothOfRelativeDimension.eq_of_nonempty Y.structureMap
    unfold gwVirtualDimension
    simp [hd0]
  have hcup : externalCupProduct ℂ 3 (schemePowerProjTop Y.over 3) (fun _ => 1) = 1 := by
    simp [externalCupProduct]
  have hpair : mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower Y.over 3))) 0
      ((externalCupProduct ℂ 3 (schemePowerProjTop Y.over 3) (fun _ => 1)) 0)
      (evaluationCycleClass Y 3 0 0 (virtualFundamentalClass Y 3 0 0)) = 1 := by
    -- Identify the total cup algebra's unit with the degree-zero class at the
    -- coefficient ring of the pairing before evaluating the cycle.
    have hone (T : TopCat.{0}) (K : Type) [CommRing K] :
        (1 : ⨁ r : ℕ, ↥(T.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) r)) 0 =
          T.singularCohomologyZeroOne (k := K) := by
      rw [(singularCohomologyCupAlgebra T K).2.1, DirectSum.of_eq_same,
        TopCat.singularCohomologyZeroOne_def]
      -- The tensor unit in ModuleCat K is the regular module.
      rfl
    rw [hcup, hone, unitZeroPairing_augmentation, pointEvalCycle_augmentation Y hIso, map_one]
  rw [primaryCorrelator_eq_pairing Y 3 0 0 hdim]
  exact hpair

end HodgeAtoms
