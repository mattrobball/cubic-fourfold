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
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.euler_special_infinity
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading.effective_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading.shifted_coefficient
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

/-- If `e 1 * b = f 0 * a` for families of central units `f` and `e`, then the product of the
Chern multiplier of `f` at `-1` and of `e` at `1` carries `a` to `b`. -/
private theorem chernMultiplier_neg_one_mul_eq {R : Type} [Ring R]
    (f e : ℤ → (Subring.center R)ˣ) (a b : R) (h : (e 1).1.1 * b = (f 0).1.1 * a) :
    (iritaniChernMultiplier f (-1) * iritaniChernMultiplier e (-(-1))).1.1 * a = b := by
  rw [neg_neg, iritaniChernMultiplier_neg_one, iritaniChernMultiplier_one]
  have hinv : ((e 1)⁻¹).1.1 * (e 1).1.1 = 1 := congrArg Subtype.val (Units.inv_mul (e 1))
  have hc : (f 0).1.1 * ((e 1)⁻¹).1.1 = ((e 1)⁻¹).1.1 * (f 0).1.1 :=
    congrArg Subtype.val (mul_comm (f 0).1 ((e 1)⁻¹).1)
  change (f 0).1.1 * ((e 1)⁻¹).1.1 * a = b
  rw [hc, mul_assoc, ← h, ← mul_assoc, hinv, one_mul]

/-- The localized restriction of a polynomial class to the three fixed components is the localized
image of its polynomial restrictions. -/
theorem exceptional_leading_aux_restriction_components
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
    ∀ p : BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ,
      masterBorelRestrictionHom X.over I g (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) p) =
        (borelLoopToRational (ComplexPoint X.over) ((borelLoopMap ((AlgHom.fst ℂ (BorelCohomologyRing (ComplexPoint X.over) ℂ) ((BorelCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) × (BorelCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ))).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) p),
         borelLoopToRational (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ((borelLoopMap ((AlgHom.fst ℂ (BorelCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) (BorelCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ)).comp ((AlgHom.snd ℂ (BorelCohomologyRing (ComplexPoint X.over) ℂ) ((BorelCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) × (BorelCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ))).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) p),
         borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) p)) := by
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
  intro p
  have happ := masterBorelRestrictionHom_apply X.over I g (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) p)
  rw [happ]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · dsimp only
    refine (localizedBorelPullback_borelLoopToRational (Point.continuousMap g.infinityComponent) _ p).trans ?_
    refine congrArg (borelLoopToRational (ComplexPoint X.over)) ?_
    refine (borelLoopPullback_eq_borelLoopMap _ _ p).trans ?_
    congr 1
    apply LinearMap.ext
    intro v
    exact (congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X.over I g v)).symm
  · dsimp only
    refine (localizedBorelPullback_borelLoopToRational (Point.continuousMap g.centerComponent) _ p).trans ?_
    refine congrArg (borelLoopToRational (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) ?_
    refine (borelLoopPullback_eq_borelLoopMap _ _ p).trans ?_
    congr 1
    apply LinearMap.ext
    intro v
    exact (congrArg (fun t => t.2.1) (masterBorelRestriction_apply (R := ℂ) X.over I g v)).symm
  · dsimp only
    refine (localizedBorelPullback_borelLoopToRational (Point.continuousMap g.special) _ p).trans ?_
    refine congrArg (borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))) ?_
    refine (borelLoopPullback_eq_borelLoopMap _ _ p).trans ?_
    congr 1
    apply LinearMap.ext
    intro v
    exact (congrArg (fun t => t.2.2) (masterBorelRestriction_apply (R := ℂ) X.over I g v)).symm

/-- The leading coefficient of the divided shifted constant and the pushforward of the translated
class from the centre have the same restriction to the centre. -/
theorem exceptional_leading_aux_center_restriction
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
        (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) (cQ : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
        (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree) (p : BorelLoopCohomologyRing F ℂ),
      (∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0) →
      coeffP 0 (0, ∅) cQ = borelLoopMap exc gam →
      borelLoopToRational F p =
        ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
      ((masterCurveCoordinates X.over I r hr hcodim g).symm
        (MasterCurveCoordinate.mk 0 0 0 (-1)))
      (masterRationalBulkSlice X I r hr hcodim g ω degree
        ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) (incl cQ)) (0, ∅))).val).coeff (-yOrb) →
      (masterBorelRestrictionHom X.over I g (borelLoopToRational F p)).2.1 =
        (masterBorelRestrictionHom X.over I g (borelLoopToRational F (borelLoopMap push.2.2
          (borelLoopLambdaTranslate (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
            (fun t x => rfl) gam)))).2.1 := by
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
  intro gam cQ p hcQsupp hcQcoeff hp
  have h3 := congrArg (fun u => (masterBorelRestrictionHom X.over I g u).2.1) hp
  refine h3.trans ?_
  have hf := shift_leading_aux_hformZ X I r hr hcodim g ω degree bulk hbulk cQ hcQsupp
    (-1) (-yOrb)
  refine hf.trans ?_
  have hidx : (-yOrb) - (⟨(0, ![0, (-1), 0]), rfl⟩ :
      masterOrdinaryCoordinateSubgroup N₁[X.over]) = 0 := by
    have h1 : (⟨(0, ![0, (-1), 0]), rfl⟩ :
        masterOrdinaryCoordinateSubgroup N₁[X.over]) = -yOrb := by
      exact masterOrdinaryCoordinate_y_neg _
    rw [h1, sub_neg_eq_add, neg_add_cancel]
  rw [hidx]
  have hinp0 : (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω)
      (masterRationalBulkSlice X I r hr hcodim g ω degree ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ)) (0, ∅))).coeff
      (0 : masterOrdinaryCoordinateSubgroup N₁[X.over]) =
      borelLoopToRational F (borelLoopMap exc gam) := by
    have h0 := shift_leading_aux_heff0 X I r hr hcodim g
    rw [← h0]
    exact (shift_leading_aux_hslice0 X I r hr hcodim g ω degree bulk hbulk cQ
      hcQsupp).trans (congrArg _ hcQcoeff)
  rw [hinp0]
  exact chernMultiplier_neg_one_mul_eq _ _ _ _
    (exceptionalZRestriction_multiplier X I r hr hcodim g h gam)

/-- The leading coefficient of the divided shifted constant restricts to zero on the blowup `X~`. -/
theorem exceptional_leading_aux_special_restriction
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
    ∀ (cQ : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
        (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree) (p : BorelLoopCohomologyRing F ℂ),
      (∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0) →
      borelLoopToRational F p =
        ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
      ((masterCurveCoordinates X.over I r hr hcodim g).symm
        (MasterCurveCoordinate.mk 0 0 0 (-1)))
      (masterRationalBulkSlice X I r hr hcodim g ω degree
        ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
      (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
      (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) (incl cQ)) (0, ∅))).val).coeff (-yOrb) →
      (masterBorelRestrictionHom X.over I g (borelLoopToRational F p)).2.2 = 0 := by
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
  intro cQ p hcQsupp hp
  have h3 := congrArg (fun u => (masterBorelRestrictionHom X.over I g u).2.2) hp
  refine h3.trans ?_
  have hf := shift_leading_aux_hformXt X I r hr hcodim g ω degree bulk hbulk cQ hcQsupp
    (-1) (-yOrb)
  refine hf.trans ?_
  have hinp0 : (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω)
      (masterRationalBulkSlice X I r hr hcodim g ω degree ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ)) (0, ∅))).coeff
      (-yOrb) = 0 := by
    have hmem_y : (0, ![0, 1, 0]) ∈
        (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1 :=
      (BlowupCoefficientRings.blowupFiberClasses_mem_qW (K := ℂ) ℂ X.over I r hr hcodim
        ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g).2
    have hyne : yOrb ≠ 0 := by
      intro hh
      have h2 : (1 : ℤ) = 0 :=
        congrArg (fun v : masterOrdinaryCoordinateSubgroup N₁[X.over] => v.val.2 1) hh
      exact one_ne_zero h2
    exact (shift_leading_aux_hvan X I r hr hcodim g ω degree bulk hbulk cQ
      hcQsupp).1 yOrb hmem_y hyne _
  rw [hinp0]
  simp

end HodgeAtoms
