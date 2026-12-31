module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_lambda_translate
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.master_borel_exceptional_gysin_pullback
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_public.localizedBorelPullback.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator.coefficient_support
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_operator.kernel
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.coefficient_shift
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.injective
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.antidiagonal_zero
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading.effective_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading.infinity_slice
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading.shift_restrictions
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.restriction_compat
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.shift_leading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw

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

/-- The coordinate vector of `x⁻¹` is the negative of that of `x`. -/
theorem masterOrdinaryCoordinate_x_neg (G : Type*) [AddCommGroup G] :
    (⟨(0, ![(-1), 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup G) =
      -⟨(0, ![1, 0, 0]), rfl⟩ := by
  refine Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
  · exact (neg_zero (G := G)).symm
  · fin_cases i <;> rfl

/-- The coordinate vector of `y⁻¹` is the negative of that of `y`. -/
theorem masterOrdinaryCoordinate_y_neg (G : Type*) [AddCommGroup G] :
    (⟨(0, ![0, (-1), 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup G) =
      -⟨(0, ![0, 1, 0]), rfl⟩ := by
  refine Subtype.ext (Prod.ext ?_ (funext fun i => ?_))
  · exact (neg_zero (G := G)).symm
  · fin_cases i <;> rfl

/-- The coefficients of `M_W` applied to the shifted constant are those of the Givental shift of
`M_W` applied to the constant, at the coordinate moved by `x⁻¹`. -/
theorem exceptional_leading_aux_shift_coefficient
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
      Index → BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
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
    let LGrading : TauCeti.InternalGrading ℂ (LocalizedBorelLoopCohomology F ℂ) ℤ :=
      ⟨localizedBorelLoopDegree F ℂ, localizedBorelLoopDegree_isInternal F ℂ⟩
    let incl := rationalBulkLatticeInclusion F D (novikovCurveDegree W) wt degree
    let P := masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk
    let coeffC (q : D) (mb) (u) : LocalizedBorelLoopCohomology F ℂ :=
      gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ) LGrading
        D (novikovCurveDegree W) wt degree q mb u
    let coeffP (q : D) (mb) (u) : BorelLoopCohomologyRing F ℂ :=
      gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F)
        D (novikovCurveDegree W) wt degree q mb u
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
    let exc := masterBorelExceptionalGysinPullback X.over
      ⟨inferInstance, inferInstance⟩ I r hr hcodim g h
    let xOrb : masterOrdinaryCoordinateSubgroup N₁[X.over] := ⟨(0, ![1, 0, 0]), rfl⟩
    let yOrb : masterOrdinaryCoordinateSubgroup N₁[X.over] := ⟨(0, ![0, 1, 0]), rfl⟩
    ∀ (cQ t : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
        (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree),
      incl t = P (-1) (incl cQ) → ∀ (q : D) (mb),
        coeffC q mb ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) (incl t)) =
          ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
      ((masterCurveCoordinates X.over I r hr hcodim g).symm
        (MasterCurveCoordinate.mk 0 0 0 (-1)))
      (masterRationalBulkSlice X I r hr hcodim g ω degree
        ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) (incl cQ)) mb)).val).coeff
            (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + -xOrb) := by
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
  intro W F D wt LGrading incl P coeffC coeffP push exc xOrb yOrb
  intro cQ t ht q mb
  have hE := @equivariantFundamentalSolutionEquiv_apply (masterEquivariantTarget X I)
    (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
    (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk
  have hinter : (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) (incl t) =
      (masterRationalBulkShift X I r hr hcodim g ω degree (-1))
        ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) (incl cQ)) := by
    refine (congrArg _ ht).trans ?_
    refine (hE _).symm.trans ?_
    refine (congrArg _ (masterConjugatedRationalBulkShift_apply X I r hr hcodim g ω degree
      bulk hbulk (-1) (incl cQ))).trans ?_
    refine (LinearEquiv.apply_symm_apply _ _).trans ?_
    exact congrArg _ (hE _)
  have hoff : (⟨(0, ![min 0 (-1), 0, 0]), rfl⟩ :
      masterOrdinaryCoordinateSubgroup N₁[X.over]) = -xOrb := by
    have e : min (0 : ℤ) (-1) = -1 := by decide
    exact (Subtype.ext (congrArg (fun a : ℤ => ((0 : N₁[X.over]), (![a, 0, 0] : Fin 3 → ℤ)))
      e)).trans (masterOrdinaryCoordinate_x_neg _)
  refine (congrArg (coeffC q mb) hinter).trans ?_
  refine ((MasterRationalBulkShiftSpec_def X I r hr hcodim g ω degree (-1) _).mp
    (masterRationalBulkShift_coefficients X I r hr hcodim g ω degree (-1)) _ q mb).trans ?_
  exact congrArg _ (congrArg _ hoff)


/-- `M_W` applied to the shifted constant is supported on the curve classes above `x - y`. -/
theorem exceptional_leading_aux_solution_support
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
      Index → BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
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
    let LGrading : TauCeti.InternalGrading ℂ (LocalizedBorelLoopCohomology F ℂ) ℤ :=
      ⟨localizedBorelLoopDegree F ℂ, localizedBorelLoopDegree_isInternal F ℂ⟩
    let incl := rationalBulkLatticeInclusion F D (novikovCurveDegree W) wt degree
    let P := masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk
    let coeffC (q : D) (mb) (u) : LocalizedBorelLoopCohomology F ℂ :=
      gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ) LGrading
        D (novikovCurveDegree W) wt degree q mb u
    let coeffP (q : D) (mb) (u) : BorelLoopCohomologyRing F ℂ :=
      gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F)
        D (novikovCurveDegree W) wt degree q mb u
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
    let exc := masterBorelExceptionalGysinPullback X.over
      ⟨inferInstance, inferInstance⟩ I r hr hcodim g h
    let xOrb : masterOrdinaryCoordinateSubgroup N₁[X.over] := ⟨(0, ![1, 0, 0]), rfl⟩
    let yOrb : masterOrdinaryCoordinateSubgroup N₁[X.over] := ⟨(0, ![0, 1, 0]), rfl⟩
    ∀ (gam : BorelLoopCohomologyRing
        (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) (cQ t : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
        (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree),
      (∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0) →
      coeffP 0 (0, ∅) cQ = borelLoopMap exc gam →
      incl t = P (-1) (incl cQ) → ∀ (q : D) (mb),
        (∀ q' : D, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q ≠
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' + (xOrb - yOrb)) →
        coeffC q mb ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) (incl t)) = 0 := by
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
  intro W F D wt LGrading incl P coeffC coeffP push exc xOrb yOrb
  intro gam cQ t hcQsupp hcQcoeff ht q mb hcond
  have heffadd := masterEffectiveOrdinaryCoordinate_add X I r hr hcodim g
  obtain ⟨-, qy, hqy⟩ := masterEffectiveOrdinaryCoordinate_exists_fibre X I r hr hcodim g
  have hqy' : masterEffectiveOrdinaryCoordinate X I r hr hcodim g qy = yOrb := hqy
  refine (exceptional_leading_aux_shift_coefficient X I r hr hcodim g h ω degree bulk hbulk
    cQ t ht q mb).trans ?_
  apply (masterBorelRestrictionHom_bijective X.over I r hr hcodim g).injective
  have hzero : (masterBorelRestrictionHom X.over I g) 0 = 0 := map_zero _
  refine Eq.trans ?_ hzero.symm
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · have hf := exceptional_leading_aux_hformX X I r hr hcodim g ω degree bulk hbulk cQ
      hcQsupp mb (-1) (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + -xOrb)
    refine hf.trans ?_
    try dsimp only
    have hidx : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + -xOrb) -
        (⟨(0, ![(-1), 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g q := by
      have h1 : (⟨(0, ![(-1), 0, 0]), rfl⟩ :
          masterOrdinaryCoordinateSubgroup N₁[X.over]) = -xOrb := by
        exact masterOrdinaryCoordinate_x_neg _
      rw [h1]; abel
    rw [hidx]
    have hz := masterFundamentalSolution_exceptional_slice_infinity X I r hr hcodim g h ω degree bulk hbulk cQ
      hcQsupp gam hcQcoeff q mb hcond
    dsimp only at hz
    rw [hz, map_zero, mul_zero]
    rfl
  · have hf := exceptional_leading_aux_hformZ X I r hr hcodim g ω degree bulk hbulk cQ
      hcQsupp mb (-1) (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + -xOrb)
    refine hf.trans ?_
    try dsimp only
    have hidx : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + -xOrb) -
        (⟨(0, ![0, (-1), 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g q - (xOrb - yOrb) := by
      have h1 : (⟨(0, ![0, (-1), 0]), rfl⟩ :
          masterOrdinaryCoordinateSubgroup N₁[X.over]) = -yOrb := by
        exact masterOrdinaryCoordinate_y_neg _
      rw [h1]; abel
    rw [hidx]
    have hinp0 : (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
        (masterBlowup_left X.over I ▸ ω)
        (masterRationalBulkSlice X I r hr hcodim g ω degree ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ)) mb)).coeff
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q - (xOrb - yOrb)) = 0 := by
      apply intoAmbientLocalizedGiventalSpace_coeff_eq_zero X I r hr hcodim g
      intro q' hEq
      apply hcond q'
      rw [← hEq]; abel
    rw [hinp0]
    simp
  · have hf := exceptional_leading_aux_hformXt X I r hr hcodim g ω degree bulk hbulk cQ
      hcQsupp mb (-1) (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + -xOrb)
    refine hf.trans ?_
    try dsimp only
    have hinp0 : (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
        (masterBlowup_left X.over I ▸ ω)
        (masterRationalBulkSlice X I r hr hcodim g ω degree ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ)) mb)).coeff
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g q + -xOrb) = 0 := by
      apply intoAmbientLocalizedGiventalSpace_coeff_eq_zero X I r hr hcodim g
      intro q'' hEq
      apply hcond (q'' + qy)
      have hqe : masterEffectiveOrdinaryCoordinate X I r hr hcodim g q =
          masterEffectiveOrdinaryCoordinate X I r hr hcodim g q'' + xOrb := by
        rw [← hEq]; abel
      rw [hqe, heffadd, hqy']
      abel
    rw [hinp0]
    simp

/-- The shifted constant is supported on the curve classes above `x - y`. -/
theorem exceptional_leading_aux_support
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
      Index → BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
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
    let LGrading : TauCeti.InternalGrading ℂ (LocalizedBorelLoopCohomology F ℂ) ℤ :=
      ⟨localizedBorelLoopDegree F ℂ, localizedBorelLoopDegree_isInternal F ℂ⟩
    let incl := rationalBulkLatticeInclusion F D (novikovCurveDegree W) wt degree
    let P := masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk
    let coeffC (q : D) (mb) (u) : LocalizedBorelLoopCohomology F ℂ :=
      gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ) LGrading
        D (novikovCurveDegree W) wt degree q mb u
    let coeffP (q : D) (mb) (u) : BorelLoopCohomologyRing F ℂ :=
      gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F)
        D (novikovCurveDegree W) wt degree q mb u
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
    let exc := masterBorelExceptionalGysinPullback X.over
      ⟨inferInstance, inferInstance⟩ I r hr hcodim g h
    let xOrb : masterOrdinaryCoordinateSubgroup N₁[X.over] := ⟨(0, ![1, 0, 0]), rfl⟩
    let yOrb : masterOrdinaryCoordinateSubgroup N₁[X.over] := ⟨(0, ![0, 1, 0]), rfl⟩
    ∀ (gam : BorelLoopCohomologyRing
        (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) (cQ t : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
        (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree),
      (∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0) →
      coeffP 0 (0, ∅) cQ = borelLoopMap exc gam →
      incl t = P (-1) (incl cQ) → ∀ (q : D) (mb),
        (∀ q' : D, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q ≠
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' + (xOrb - yOrb)) →
        coeffC q mb (incl t) = 0 := by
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
  intro W F D wt LGrading incl P coeffC coeffP push exc xOrb yOrb
  intro gam cQ t hcQsupp hcQcoeff ht q mb hcond
  refine @equivariantFundamentalSolutionOperator_coeff_eq_zero_of_apply
    (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g)
    (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree
    (fun a => bulk a) hbulk (incl t)
    (fun q => ∀ q' : D, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q ≠
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' + (xOrb - yOrb))
    (fun e₁ e₂ h q' hq' => h (e₁ + q') ?_)
    (exceptional_leading_aux_solution_support X I r hr hcodim g h ω degree bulk hbulk gam cQ t
      hcQsupp hcQcoeff ht) q mb hcond
  rw [masterEffectiveOrdinaryCoordinate_add, masterEffectiveOrdinaryCoordinate_add, hq',
    add_assoc]


/-- The leading coefficient of the shifted constant divided by `x y⁻¹` is the coefficient at `y⁻¹`
of the Givental shift of `M_W` applied to the constant. -/
theorem exceptional_leading_aux_leading_coefficient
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
      Index → BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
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
    let LGrading : TauCeti.InternalGrading ℂ (LocalizedBorelLoopCohomology F ℂ) ℤ :=
      ⟨localizedBorelLoopDegree F ℂ, localizedBorelLoopDegree_isInternal F ℂ⟩
    let incl := rationalBulkLatticeInclusion F D (novikovCurveDegree W) wt degree
    let P := masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk
    let coeffC (q : D) (mb) (u) : LocalizedBorelLoopCohomology F ℂ :=
      gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ) LGrading
        D (novikovCurveDegree W) wt degree q mb u
    let coeffP (q : D) (mb) (u) : BorelLoopCohomologyRing F ℂ :=
      gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F)
        D (novikovCurveDegree W) wt degree q mb u
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
    let exc := masterBorelExceptionalGysinPullback X.over
      ⟨inferInstance, inferInstance⟩ I r hr hcodim g h
    let xOrb : masterOrdinaryCoordinateSubgroup N₁[X.over] := ⟨(0, ![1, 0, 0]), rfl⟩
    let yOrb : masterOrdinaryCoordinateSubgroup N₁[X.over] := ⟨(0, ![0, 1, 0]), rfl⟩
    ∀ (gam : BorelLoopCohomologyRing
        (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) (cQ t s : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
        (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree) (qxy : D),
      (∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0) →
      coeffP 0 (0, ∅) cQ = borelLoopMap exc gam →
      incl t = P (-1) (incl cQ) →
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g qxy = xOrb - yOrb →
      (∀ (q : D) mb, coeffP q mb s = coeffP (q + qxy) mb t) →
      borelLoopToRational F (coeffP 0 (0, ∅) s) =
        ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
      ((masterCurveCoordinates X.over I r hr hcodim g).symm
        (MasterCurveCoordinate.mk 0 0 0 (-1)))
      (masterRationalBulkSlice X I r hr hcodim g ω degree
        ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) (incl cQ)) (0, ∅))).val).coeff (-yOrb) := by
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
  intro W F D wt LGrading incl P coeffC coeffP push exc xOrb yOrb
  intro gam cQ t s qxy hcQsupp hcQcoeff ht hnxy' hs
  have heffadd := masterEffectiveOrdinaryCoordinate_add X I r hr hcodim g
  have heffinj := masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
  have htri := exceptional_leading_aux_support X I r hr hcodim g h ω degree bulk hbulk gam cQ t
    hcQsupp hcQcoeff ht
  have hself : coeffC qxy (0, ∅) ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) (incl t)) =
      coeffC qxy (0, ∅) (incl t) := by
    refine @equivariantFundamentalSolutionOperator_coeff_eq_self
      (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g)
      (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree
      (fun a => bulk a) hbulk (incl t) qxy (0, ∅) ?_
    intro e₁ e₂ p₁ p₂ s' he hp hs' hne
    have he₁ : e₁ ≠ 0 := by
      rcases hne with h | h | h
      · exact h
      · exact absurd (add_eq_zero.mp hp).1 h
      · exact absurd (Finset.subset_empty.mp hs') h
    refine htri e₂ _ fun q' hq' => ?_
    have he₂ : e₂ = q' + qxy := by
      apply heffinj
      rw [hq', heffadd, hnxy']
    have hpos : 0 < wt e₁ := effectiveCurveEnergy_pos (masterEquivariantTarget X I) ω e₁ he₁
    have hnn : 0 ≤ wt q' := effectiveCurveEnergy_nonneg (masterEquivariantTarget X I) ω q'
    have hadd : wt qxy = wt e₁ + (wt q' + wt qxy) := by
      rw [← map_add, ← map_add, ← he₂, he]
    linarith
  have hinclcoeff : coeffC qxy (0, ∅) (incl t) =
      borelLoopToRational F (coeffP qxy (0, ∅) t) := by
    simp only [coeffC, coeffP, incl]
    rw [rationalBulkLatticeInclusion_eq_map, gradedNovikovBulkMap_coeff]
  have h0 : coeffP 0 (0, ∅) s = coeffP qxy (0, ∅) t := by
    rw [hs, zero_add]
  refine (congrArg _ h0).trans (hinclcoeff.symm.trans (hself.symm.trans ?_))
  refine (exceptional_leading_aux_shift_coefficient X I r hr hcodim g h ω degree bulk hbulk
    cQ t ht qxy (0, ∅)).trans (congrArg _ ?_)
  rw [hnxy']; abel


end HodgeAtoms
