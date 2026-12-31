module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerGrading
public import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator.coefficient_support
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.infinity_component
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- Let `cQ` be the constant series with value the exceptional Gysin pullback of a loop class of the
centre. A coefficient of `M (incl cQ)` at a curve class which is not `x - y` plus an effective class
restricts to zero on the infinity component. -/
theorem masterFundamentalSolution_exceptional_slice_infinity
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (degree : Index → ℕ)
    (bulk : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      Index → BorelCohomologyRing ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction
        (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul (masterBlowup X.over I)
    let W := masterEquivariantTarget X I
    let F := ComplexPoint W.over
    let D := effectiveNumericalCurveClasses W.structureMap
    let wt : D →+ ℝ := (ampleCurveEnergy W.structureMap ω).comp D.subtype
    let coeffP (q : D) (mb) (u) : BorelLoopCohomologyRing F ℂ :=
      gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F)
        D (novikovCurveDegree W) wt degree q mb u
    let exc := masterBorelExceptionalGysinPullback X.over
      ⟨inferInstance, inferInstance⟩ I r hr hcodim g h
    ∀ (cQ : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree)
      (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0)
      (gam : BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ),
      coeffP 0 (0, ∅) cQ = borelLoopMap exc gam →
      ∀ (q : D) (mb),
        (∀ q' : D, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q ≠ masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' + ((⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) - (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]))) →
        let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
        let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
        let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb));
        ((masterBorelRestrictionHom X.over I g) (Inp.coeff (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q))).1 = 0 := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction
      (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  intro W F D wt coeffP exc cQ hcQ gam hc0 q mb hq Mop InclC Inp
  have hincl : ∀ (q : D) mb, gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ)
      ⟨localizedBorelLoopDegree F ℂ, localizedBorelLoopDegree_isInternal F ℂ⟩ D
        (novikovCurveDegree W) wt degree q mb InclC = borelLoopToRational F (coeffP q mb cQ) := by
    intro q mb
    simp only [InclC]
    rw [rationalBulkLatticeInclusion_eq_map, gradedNovikovBulkMap_coeff]
  have h1 := masterRationalBulkSlice_coeff X I r hr hcodim g ω degree (Mop InclC) mb q
  have h2 := @equivariantFundamentalSolutionOperator_coeff_of_constant (masterEquivariantTarget X I)
    (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
    (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk InclC
    (fun q mb h => by rw [hincl, hcQ q mb h, map_zero]) q mb
  have h3 := masterFundamentalSolution_exceptional_infinity_component X I r hr hcodim g h
    (masterBlowup_left X.over I ▸ ω) degree (fun a => bulk a) hbulk q (bulkIndexExponent mb) hq gam
  refine (congrArg (fun u => (masterBorelRestrictionHom X.over I g u).1) (h1.trans h2)).trans ?_
  rw [hincl, hc0]
  exact h3

end HodgeAtoms
