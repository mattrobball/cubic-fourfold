module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_slice
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.api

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

/-- Restriction to the infinity component `X` of a bulk slice of `M (incl cQ)` after the Givental shift by `k`. -/
theorem exceptional_leading_aux_hformX
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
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
    let ρ := masterBorelRestriction (R := ℂ) X.over I g
    let rXloop : BorelLoopCohomologyRing F ℂ →
        BorelLoopCohomologyRing (ComplexPoint X.over) ℂ :=
      borelLoopMap ((AlgHom.fst ℂ _ _).comp ρ).toLinearMap
    let rXtloop : BorelLoopCohomologyRing F ℂ →
        BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ :=
      borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0) (mb),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb);
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb)).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb)).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb));
    (∀ (k : ℤ) (d : masterOrdinaryCoordinateSubgroup _),
      ((masterBorelRestrictionHom X.over I g) ((((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)) Slc).val)).coeff d)).1 =
        (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)) (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).1.choose_spec.unit) k).1.1 *
          localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
            ((masterBorelRestrictionHom X.over I g) ((Inp).coeff (d - (⟨(0, ![k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)))).1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ mb
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  letI := g.action
  letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
  let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
  let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
  let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
  let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
  let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb);
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb)).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb)).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb));
  -- The fundamental solution has leading term the identity, intertwining `P` with
  -- the rational bulk shift `𝒮`.
  have hspec2 : ∀ k : ℤ, MasterPureCocharacterFixedRestrictionsSpec X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω) k
      (masterRationalBulkSlice X I r hr hcodim g ω degree
        ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
          (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
          (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk)
          ((rationalBulkLatticeInclusion ((ComplexPoint (masterEquivariantTarget X I).over))
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
            (novikovCurveDegree (masterEquivariantTarget X I))
            ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
            degree) cQ)) mb)
      ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
        ((masterCurveCoordinates X.over I r hr hcodim g).symm
          (MasterCurveCoordinate.mk 0 0 0 k))
        (masterRationalBulkSlice X I r hr hcodim g ω degree
          ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
            (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
            (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk)
            ((rationalBulkLatticeInclusion ((ComplexPoint (masterEquivariantTarget X I).over))
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
              (novikovCurveDegree (masterEquivariantTarget X I))
              ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
                (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
              degree) cQ)) mb)).val) := by
    intro k
    exact (iritaniShiftPreservation X I r hr hcodim g ω degree bulk hbulk).2.1 k _
  have hformX : ∀ (k : ℤ) (d : masterOrdinaryCoordinateSubgroup _),
      ((masterBorelRestrictionHom X.over I g) ((((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)) Slc).val)).coeff d)).1 =
        (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)) (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).1.choose_spec.unit) k).1.1 *
          localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
            ((masterBorelRestrictionHom X.over I g) ((Inp).coeff (d - (⟨(0, ![k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)))).1 := by
    intro k d
    exact (((masterPureCocharacterFixedRestrictionsSpec_def X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω) k _ _).mp (hspec2 k)).2 d).1
  exact hformX

/-- Restriction to the centre component `Z` of a bulk slice of `M (incl cQ)` after the Givental shift by `k`. -/
theorem exceptional_leading_aux_hformZ
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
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
    let ρ := masterBorelRestriction (R := ℂ) X.over I g
    let rXloop : BorelLoopCohomologyRing F ℂ →
        BorelLoopCohomologyRing (ComplexPoint X.over) ℂ :=
      borelLoopMap ((AlgHom.fst ℂ _ _).comp ρ).toLinearMap
    let rXtloop : BorelLoopCohomologyRing F ℂ →
        BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ :=
      borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0) (mb),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb);
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb)).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb)).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb));
    (∀ (k : ℤ) (d : masterOrdinaryCoordinateSubgroup _),
      ((masterBorelRestrictionHom X.over I g) ((((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)) Slc).val)).coeff d)).2.1 =
        ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ)) (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.1.choose_spec.unit) k) * (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ)) (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.1.choose_spec.unit) (-k))).1.1 *
          localizedBorelTranslate (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun _ _ => rfl) k
            ((masterBorelRestrictionHom X.over I g) ((Inp).coeff (d - (⟨(0, ![0, k, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)))).2.1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ mb
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  letI := g.action
  letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
  let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
  let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
  let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
  let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
  let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb);
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb)).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb)).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb));
  -- The fundamental solution has leading term the identity, intertwining `P` with
  -- the rational bulk shift `𝒮`.
  have hspec2 : ∀ k : ℤ, MasterPureCocharacterFixedRestrictionsSpec X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω) k
      (masterRationalBulkSlice X I r hr hcodim g ω degree
        ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
          (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
          (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk)
          ((rationalBulkLatticeInclusion ((ComplexPoint (masterEquivariantTarget X I).over))
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
            (novikovCurveDegree (masterEquivariantTarget X I))
            ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
            degree) cQ)) mb)
      ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
        ((masterCurveCoordinates X.over I r hr hcodim g).symm
          (MasterCurveCoordinate.mk 0 0 0 k))
        (masterRationalBulkSlice X I r hr hcodim g ω degree
          ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
            (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
            (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk)
            ((rationalBulkLatticeInclusion ((ComplexPoint (masterEquivariantTarget X I).over))
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
              (novikovCurveDegree (masterEquivariantTarget X I))
              ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
                (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
              degree) cQ)) mb)).val) := by
    intro k
    exact (iritaniShiftPreservation X I r hr hcodim g ω degree bulk hbulk).2.1 k _
  have hformZ : ∀ (k : ℤ) (d : masterOrdinaryCoordinateSubgroup _),
      ((masterBorelRestrictionHom X.over I g) ((((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)) Slc).val)).coeff d)).2.1 =
        ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ)) (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.1.choose_spec.unit) k) * (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ)) (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.1.choose_spec.unit) (-k))).1.1 *
          localizedBorelTranslate (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun _ _ => rfl) k
            ((masterBorelRestrictionHom X.over I g) ((Inp).coeff (d - (⟨(0, ![0, k, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)))).2.1 := by
    intro k d
    exact (((masterPureCocharacterFixedRestrictionsSpec_def X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω) k _ _).mp (hspec2 k)).2 d).2.1
  exact hformZ

/-- Restriction to the special component `Bl_Z X` of a bulk slice of `M (incl cQ)` after the Givental shift by `k`. -/
theorem exceptional_leading_aux_hformXt
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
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
    let ρ := masterBorelRestriction (R := ℂ) X.over I g
    let rXloop : BorelLoopCohomologyRing F ℂ →
        BorelLoopCohomologyRing (ComplexPoint X.over) ℂ :=
      borelLoopMap ((AlgHom.fst ℂ _ _).comp ρ).toLinearMap
    let rXtloop : BorelLoopCohomologyRing F ℂ →
        BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ :=
      borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0) (mb),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb);
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb)).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb)).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb));
    (∀ (k : ℤ) (d : masterOrdinaryCoordinateSubgroup _),
      ((masterBorelRestrictionHom X.over I g) ((((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)) Slc).val)).coeff d)).2.2 =
        (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ)) (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.2.choose_spec.unit) (-k)).1.1 *
          localizedBorelTranslate (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun _ _ => rfl) k
            ((masterBorelRestrictionHom X.over I g) ((Inp).coeff d)).2.2) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ mb
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
  letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
  letI := trivialTorusAction_continuousSMul
    (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
  letI := g.action
  letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (ComplexPoint (masterBlowup X.over I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X.over I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X.over I)
  let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
  let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
  let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
  let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
  let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
  let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb);
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb)).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb)).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) mb));
  -- The fundamental solution has leading term the identity, intertwining `P` with
  -- the rational bulk shift `𝒮`.
  have hspec2 : ∀ k : ℤ, MasterPureCocharacterFixedRestrictionsSpec X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω) k
      (masterRationalBulkSlice X I r hr hcodim g ω degree
        ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
          (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
          (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk)
          ((rationalBulkLatticeInclusion ((ComplexPoint (masterEquivariantTarget X I).over))
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
            (novikovCurveDegree (masterEquivariantTarget X I))
            ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
            degree) cQ)) mb)
      ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
        ((masterCurveCoordinates X.over I r hr hcodim g).symm
          (MasterCurveCoordinate.mk 0 0 0 k))
        (masterRationalBulkSlice X I r hr hcodim g ω degree
          ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
            (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
            (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk)
            ((rationalBulkLatticeInclusion ((ComplexPoint (masterEquivariantTarget X I).over))
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
              (novikovCurveDegree (masterEquivariantTarget X I))
              ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
                (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
              degree) cQ)) mb)).val) := by
    intro k
    exact (iritaniShiftPreservation X I r hr hcodim g ω degree bulk hbulk).2.1 k _
  have hformXt : ∀ (k : ℤ) (d : masterOrdinaryCoordinateSubgroup _),
      ((masterBorelRestrictionHom X.over I g) ((((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)) Slc).val)).coeff d)).2.2 =
        (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ)) (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.2.choose_spec.unit) (-k)).1.1 *
          localizedBorelTranslate (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun _ _ => rfl) k
            ((masterBorelRestrictionHom X.over I g) ((Inp).coeff d)).2.2 := by
    intro k d
    exact (((masterPureCocharacterFixedRestrictionsSpec_def X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω) k _ _).mp (hspec2 k)).2 d).2.2
  exact hformXt

end HodgeAtoms
