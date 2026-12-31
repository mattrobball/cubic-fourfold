module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift
import HodgeAtoms.Nodes.«def».iritani.master_rational_bulk_shift.api
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_lambda_translate
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_lambda_translate_neg
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading_public.borelLoopIntegerDegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.m_leading
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.restriction_compat
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.antidiagonal_zero
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.euler_special_infinity
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.lambda_translate_degree
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.degree_shift
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.push
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.finite_fixed_restrictions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

/-- Leading terms of the conjugated rational bulk shifts on constants, in the
numerical completion. For a polynomial class `cQ` supported at the zero curve
class and the trivial bulk monomial, with leading coefficient `c`:
`LT(P(1)(incl c)) = i_Xt*(e^{-z∂λ} i_Xt^* c)` and
`LT(P(-1)(incl c)) = i_X*(e^{z∂λ} i_X^* c)`, where `P(k)` is
`masterConjugatedRationalBulkShift`, `incl` is `rationalBulkLatticeInclusion`,
`LT` is the coefficient at curve class `0` and bulk monomial `(0, ∅)` in the
localized completion, the restrictions and pushforwards are extended
coefficientwise in `z` (`borelLoopMap`), the translations are
`borelLoopLambdaTranslateNeg`/`borelLoopLambdaTranslate`, and polynomial
classes are mapped to localized ones by `borelLoopToRational`. If `c` is
homogeneous of degree `n` for the integer loop grading, both leading terms
are homogeneous of degree `n + 2` (for `P(-1)` this is with its factor `x`
included in the normalization). -/
theorem shift_leading_aux_homog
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
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
    ∀ (heq1 : coeffC 0 (0, ∅) (P 1 InclC) = borelLoopToRational F (borelLoopMap push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) (rXtloop CoeFP)))) (heqm1 : coeffC 0 (0, ∅) (P (-1) InclC) = borelLoopToRational F (borelLoopMap push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) (rXloop CoeFP)))),
      ∀ n : ℤ, coeffP 0 (0, ∅) cQ ∈ borelLoopIntegerDegree (R := ℂ) F n →
        coeffC 0 (0, ∅) (P 1 InclC) ∈ localizedBorelLoopDegree F ℂ (n + 2) ∧
        coeffC 0 (0, ∅) (P (-1) InclC) ∈ localizedBorelLoopDegree F ℂ (n + 2)
      := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ _ _ _ _ _ _ _ _ _ _ heq1 heqm1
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
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
  · intro n hn
    have hpushdeg : ∀ (u : BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ),
        u ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) n →
        borelLoopMap Push.1 u ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint (masterEquivariantTarget X I).over) (n + 2) := by
      intro u hu
      apply borelLoopMap_mem_borelLoopIntegerDegree_add _ 2 _ n u hu
      intro a k hk j hj
      have hdecomp : a = DirectSum.lof ℂ ℕ _ k (a k) := by
        rw [DirectSum.lof_eq_of]
        apply DirectSum.ext
        intro m
        by_cases hmk : m = k
        · subst hmk
          simp [DirectSum.of_apply]
        · rw [hk m hmk]
          simp [DirectSum.of_apply, show k ≠ m from fun h => hmk h.symm]
      rw [hdecomp]
      exact masterBorelSupportGysin_fst_component_eq_zero X.over I r hr hcodim g k j hj (a k)
    have hpushdeg2 : ∀ (u : BorelLoopCohomologyRing (ComplexPoint X.over) ℂ),
        u ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint X.over) n →
        borelLoopMap Push.2.1 u ∈ borelLoopIntegerDegree (R := ℂ) (ComplexPoint (masterEquivariantTarget X I).over) (n + 2) := by
      intro u hu
      apply borelLoopMap_mem_borelLoopIntegerDegree_add _ 2 _ n u hu
      intro a k hk j hj
      have hdecomp : a = DirectSum.lof ℂ ℕ _ k (a k) := by
        rw [DirectSum.lof_eq_of]
        apply DirectSum.ext
        intro m
        by_cases hmk : m = k
        · subst hmk
          simp [DirectSum.of_apply]
        · rw [hk m hmk]
          simp [DirectSum.of_apply, show k ≠ m from fun h => hmk h.symm]
      rw [hdecomp]
      exact masterBorelSupportGysin_snd_component_eq_zero X.over I r hr hcodim g k j hj (a k)
    have hn' : CoeFP ∈ borelLoopIntegerDegree (R := ℂ)
        (ComplexPoint (masterEquivariantTarget X I).over) n := hn
    have hdeg_rX : ∀ (a : BorelCohomologyRing
          (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (k : ℕ),
        (∀ j ≠ k, a j = 0) → ∀ j ≠ k,
          (((AlgHom.fst ℂ _ _).comp
            (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap a) j = 0 := by
      intro a k hk j hj
      exact (congrArg (fun t => t.1 j) (masterBorelRestriction_apply (R := ℂ) X.over I g a)).trans
        (borelCohomologyRingPullback_of_component _ _ a k hk j hj)
    have hdeg_rXt : ∀ (a : BorelCohomologyRing
          (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (k : ℕ),
        (∀ j ≠ k, a j = 0) → ∀ j ≠ k,
          (((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp
            (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap a) j = 0 := by
      intro a k hk j hj
      exact (congrArg (fun t => t.2.2 j) (masterBorelRestriction_apply (R := ℂ) X.over I g a)).trans
        (borelCohomologyRingPullback_of_component _ _ a k hk j hj)
    constructor
    · rw [heq1]
      have htr : borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP) ∈
          borelLoopIntegerDegree (R := ℂ) (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) n := by
        exact borelLoopLambdaTranslateNeg_mem_borelLoopIntegerDegree (fun t x => rfl) n _ (by
          have h := borelLoopMap_mem_borelLoopIntegerDegree_add _ 0 (fun a k hk j hj => hdeg_rXt a k hk j (by simpa using hj)) n CoeFP hn'
          rw [Nat.cast_zero, add_zero] at h
          exact h)
      exact borelLoopLocalization_preservesDegree (ComplexPoint (masterEquivariantTarget X I).over) (n + 2) (hpushdeg _ htr)
    · rw [heqm1]
      have htr : borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP) ∈
          borelLoopIntegerDegree (R := ℂ) (ComplexPoint X.over) n := by
        exact borelLoopLambdaTranslate_mem_borelLoopIntegerDegree (fun t x => rfl) n _ (by
          have h := borelLoopMap_mem_borelLoopIntegerDegree_add _ 0 (fun a k hk j hj => hdeg_rX a k hk j (by simpa using hj)) n CoeFP hn'
          rw [Nat.cast_zero, add_zero] at h
          exact h)
      exact borelLoopLocalization_preservesDegree (ComplexPoint (masterEquivariantTarget X I).over) (n + 2) (hpushdeg2 _ htr)
theorem shift_leading_aux_rhs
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
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
      ((((masterBorelRestrictionHom X.over I g) (borelLoopToRational ((ComplexPoint (masterEquivariantTarget X I).over)) (borelLoopMap push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) (rXtloop CoeFP))))) = (0, 0, (localizedLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) - embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 (masterExceptionalDivisorClass X.over I g))) * borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) (rXtloop CoeFP)))) ∧ (((masterBorelRestrictionHom X.over I g) (borelLoopToRational ((ComplexPoint (masterEquivariantTarget X I).over)) (borelLoopMap push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) (rXloop CoeFP))))) = ((-(localizedLambda (ComplexPoint X.over))) * borelLoopToRational (ComplexPoint X.over) (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) (rXloop CoeFP)), 0, 0))) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ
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
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
  have hRestr : ∀ p : BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ,
      masterBorelRestrictionHom X.over I g (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) p) =
        (borelLoopToRational (ComplexPoint X.over) ((borelLoopMap ((AlgHom.fst ℂ (BorelCohomologyRing (ComplexPoint X.over) ℂ) ((BorelCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) × (BorelCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ))).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) p),
         borelLoopToRational (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ((borelLoopMap ((AlgHom.fst ℂ (BorelCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) (BorelCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ)).comp ((AlgHom.snd ℂ (BorelCohomologyRing (ComplexPoint X.over) ℂ) ((BorelCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) × (BorelCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ))).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) p),
         borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) p)) := by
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
  have hRHS1X : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))).1 = 0 := by
    have hrestr : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))).1 =
        borelLoopToRational (ComplexPoint X.over) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP)))) :=
      congrArg Prod.fst
        (hRestr (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))
    rw [hrestr]
    have h2 : (borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))) = 0 :=
      (borelLoopMap_push_eq_zero _ _ (fun a => by simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.fst_apply]; exact (masterBorelSupportGysin_fst_restriction_eq_zero X.over I r hr hcodim g a).1) _)
    rw [h2, map_zero]
  have hRHS1Z : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))).2.1 = 0 := by
    have hrestr : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))).2.1 =
        borelLoopToRational (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP)))) :=
      congrArg (fun t => t.2.1)
        (hRestr (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))
    rw [hrestr]
    have h2 : (borelLoopMap ((AlgHom.fst ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))) = 0 :=
      (borelLoopMap_push_eq_zero _ _ (fun a => by simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.fst_apply, AlgHom.snd_apply]; exact (masterBorelSupportGysin_fst_restriction_eq_zero X.over I r hr hcodim g a).2) _)
    rw [h2, map_zero]
  have hRHS1Xt : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))).2.2 =
      (localizedLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) - embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 (masterExceptionalDivisorClass X.over I g))) * borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP)) := by
    have hrestr : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))).2.2 =
        borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP)))) :=
      congrArg (fun t => t.2.2)
        (hRestr (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))
    rw [hrestr]
    have h2 : (borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))) =
        Polynomial.C (borelLambda _ ℂ -
          ordinaryToBorelCohomology _ (fun t x => rfl) (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 (masterExceptionalDivisorClass X.over I g))) * (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP)) :=
      (borelLoopMap_push_eq_mul _ _ _ (fun a => by simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.snd_apply]; exact masterBorelSupportGysin_special_restriction X I r hr hcodim g a) _)
    rw [h2, borelLoopToRational_mul, map_sub, map_sub, borelLoopToRational_C_lambda]
    have hterm : borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
        (Polynomial.C (ordinaryToBorelCohomology
          (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl)
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            (masterExceptionalDivisorClass X.over I g)))) =
        embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            (masterExceptionalDivisorClass X.over I g)) :=
      (borelLoopToRational_C_ordinary _ _ _).trans
        (embedOrdinaryToLocalized_spec.1 _ _).symm
    rw [hterm]
  have hloop0 : ∀ u : BorelLoopCohomologyRing (ComplexPoint X.over) ℂ,
      (borelLoopMap ((AlgHom.fst ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) (borelLoopMap Push.2.1 u) = 0 ∧ (borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) (borelLoopMap Push.2.1 u) = 0 := by
    intro u
    constructor
    · exact borelLoopMap_push_eq_zero _ _ (fun a => by
        simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.fst_apply, AlgHom.snd_apply]
        exact (masterBorelSupportGysin_snd_fst_restriction_eq_zero X.over I r hr hcodim g a).2) _
    · exact borelLoopMap_push_eq_zero _ _ (fun a => by
        simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.snd_apply]
        exact (masterBorelSupportGysin_snd_fst_restriction_eq_zero X.over I r hr hcodim g a).1) _
  have hRHS2X : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))))).1 =
      (-(localizedLambda (ComplexPoint X.over))) * borelLoopToRational (ComplexPoint X.over) (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)) := by
    have hrestr : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))))).1 =
        borelLoopToRational (ComplexPoint X.over) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)))) :=
      congrArg Prod.fst
        (hRestr (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))))
    rw [hrestr]
    have h2 : (borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))) = Polynomial.C (-(borelLambda _ ℂ)) * (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)) :=
      (borelLoopMap_push_eq_mul _ _ _ (fun a => by simp only [AlgHom.toLinearMap_apply, AlgHom.comp_apply, AlgHom.fst_apply]; exact masterBorelSupportGysin_infinity_restriction X I r hr hcodim g a) _)
    rw [h2, borelLoopToRational_mul]
    simp only [map_neg, borelLoopToRational_C_lambda]
  have hRHS2Z : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))))).2.1 = 0 := by
    have hrestr : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))))).2.1 =
        borelLoopToRational (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)))) :=
      congrArg (fun t => t.2.1)
        (hRestr (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))))
    rw [hrestr, (hloop0 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))).1, map_zero]
  have hRHS2Xt : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))))).2.2 = 0 := by
    have hrestr : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))))).2.2 =
        borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)))) :=
      congrArg (fun t => t.2.2)
        (hRestr (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))))
    rw [hrestr, (hloop0 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))).2, map_zero]
  have hrhs1 : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational ((ComplexPoint (masterEquivariantTarget X I).over)) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))) = (0, 0, (localizedLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) - embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 (masterExceptionalDivisorClass X.over I g))) * borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))) :=
    Prod.ext hRHS1X (Prod.ext hRHS1Z hRHS1Xt)
  have hrhs2 : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational ((ComplexPoint (masterEquivariantTarget X I).over)) (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))))) = ((-(localizedLambda (ComplexPoint X.over))) * borelLoopToRational (ComplexPoint X.over) (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)), 0, 0) :=
    Prod.ext hRHS2X (Prod.ext hRHS2Z hRHS2Xt)
  exact ⟨hrhs1, hrhs2⟩

theorem shift_leading_aux_heff0
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    masterEffectiveOrdinaryCoordinate X I r hr hcodim g 0 = 0 := by
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    apply Subtype.ext
    rw [masterEffectiveOrdinaryCoordinate_val]
    simp only [ZeroMemClass.coe_zero]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  -- Slice coefficient at the zero ordinary class.


theorem shift_leading_aux_hslice0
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
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
    ((intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
          (masterBlowup_left X.over I ▸ ω)
        (masterRationalBulkSlice X I r hr hcodim g ω degree
          ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
            (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
            (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk)
            ((rationalBulkLatticeInclusion ((ComplexPoint (masterEquivariantTarget X I).over))
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
              (novikovCurveDegree (masterEquivariantTarget X I))
              ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
                (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
              degree) cQ)) (0, ∅))).coeff
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g 0) =
        borelLoopToRational ((ComplexPoint (masterEquivariantTarget X I).over))
          (gradedNovikovBulkCoeff ℂ
            (BorelLoopCohomologyRing ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
            (borelLoopIntegerGrading ((ComplexPoint (masterEquivariantTarget X I).over)))
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
            (novikovCurveDegree (masterEquivariantTarget X I))
            ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
            degree 0 (0, ∅) cQ)) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ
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
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
  -- The fundamental solution has leading term the identity, intertwining `P` with
  -- the rational bulk shift `𝒮`.
  have hMcoeff : ∀ v : gradedNovikovBulkCompletion ℂ
        (LocalizedBorelLoopCohomology ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
        ⟨localizedBorelLoopDegree ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ,
          localizedBorelLoopDegree_isInternal _ ℂ⟩
        (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
        (novikovCurveDegree (masterEquivariantTarget X I))
        ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
        degree,
      gradedNovikovBulkCoeff ℂ
          (LocalizedBorelLoopCohomology ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
          ⟨localizedBorelLoopDegree ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ,
            localizedBorelLoopDegree_isInternal _ ℂ⟩
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (novikovCurveDegree (masterEquivariantTarget X I))
          ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
          degree 0 (0, ∅)
          ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
            (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
            (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) v) =
        gradedNovikovBulkCoeff ℂ
          (LocalizedBorelLoopCohomology ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
          ⟨localizedBorelLoopDegree ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ,
            localizedBorelLoopDegree_isInternal _ ℂ⟩
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (novikovCurveDegree (masterEquivariantTarget X I))
          ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
          degree 0 (0, ∅) v := by
    intro v
    exact equivariantFundamentalSolutionOperator_coeff_zero X I r hr hcodim g ω degree bulk hbulk v
  -- `M (P k x) = 𝒮 k (M x)`, hence the leading coefficients agree.
  have hcoeffw :
      gradedNovikovBulkCoeff ℂ
          (LocalizedBorelLoopCohomology ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
          ⟨localizedBorelLoopDegree ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ,
            localizedBorelLoopDegree_isInternal _ ℂ⟩
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (novikovCurveDegree (masterEquivariantTarget X I))
          ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
          degree 0 (0, ∅)
          ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
            (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
            (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk)
            ((rationalBulkLatticeInclusion ((ComplexPoint (masterEquivariantTarget X I).over))
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
              (novikovCurveDegree (masterEquivariantTarget X I))
              ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
                (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
              degree) cQ)) =
        borelLoopToRational ((ComplexPoint (masterEquivariantTarget X I).over))
          (gradedNovikovBulkCoeff ℂ
            (BorelLoopCohomologyRing ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
            (borelLoopIntegerGrading ((ComplexPoint (masterEquivariantTarget X I).over)))
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
            (novikovCurveDegree (masterEquivariantTarget X I))
            ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
            degree 0 (0, ∅) cQ) := by
    rw [hMcoeff, rationalBulkLatticeInclusion_eq_map, gradedNovikovBulkMap_coeff]
  have heff0 := shift_leading_aux_heff0 X I r hr hcodim g
  have hslice0 :
      (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
          (masterBlowup_left X.over I ▸ ω)
        (masterRationalBulkSlice X I r hr hcodim g ω degree
          ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
            (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
            (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk)
            ((rationalBulkLatticeInclusion ((ComplexPoint (masterEquivariantTarget X I).over))
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
              (novikovCurveDegree (masterEquivariantTarget X I))
              ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
                (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
              degree) cQ)) (0, ∅))).coeff
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g 0) =
        borelLoopToRational ((ComplexPoint (masterEquivariantTarget X I).over))
          (gradedNovikovBulkCoeff ℂ
            (BorelLoopCohomologyRing ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
            (borelLoopIntegerGrading ((ComplexPoint (masterEquivariantTarget X I).over)))
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
            (novikovCurveDegree (masterEquivariantTarget X I))
            ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
              (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
            degree 0 (0, ∅) cQ) := by
    rw [masterRationalBulkSlice_coeff]
    exact hcoeffw
  -- Vanishing of ambient slice coefficients at negative effective classes.
  exact hslice0


theorem shift_leading_aux_hvan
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
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
    (∀ (d : masterOrdinaryCoordinateSubgroup _),
      d.val ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1 → d ≠ 0 →
      ∀ s : localizedRationalGiventalSpace X.over I r hr hcodim g
          (masterBlowup_left X.over I ▸ ω),
        (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
            (masterBlowup_left X.over I ▸ ω) s).coeff (-d) = 0) ∧ ((0, ![1, 0, 0]) ∈
      (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ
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
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
  -- The fundamental solution has leading term the identity, intertwining `P` with
  -- the rational bulk shift `𝒮`.
  have hQW := BlowupCoefficientRings.blowupFiberClasses_mem_qW (K := ℂ) ℂ X.over I r hr
    hcodim ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  have hmem_x : (0, ![1, 0, 0]) ∈
      (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1 := by
    have hsum := AddSubmonoid.add_mem _ hQW.1 hQW.2
    convert hsum using 1
    refine Prod.ext (add_zero _).symm (funext fun i => ?_)
    fin_cases i <;> norm_num [Pi.add_apply]
  have hvan : ∀ (d : masterOrdinaryCoordinateSubgroup _),
      d.val ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1 → d ≠ 0 →
      ∀ s : localizedRationalGiventalSpace X.over I r hr hcodim g
          (masterBlowup_left X.over I ▸ ω),
        (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g
            (masterBlowup_left X.over I ▸ ω) s).coeff (-d) = 0 := by
    intro d hd hd0 s
    exact intoAmbientLocalizedGiventalSpace_coeff_neg_eq_zero X.over I r hr hcodim g
      (masterBlowup_left X.over I ▸ ω) s d hd hd0
  -- The three fixed-component formulas for the rational shift of the slice.
  exact ⟨hvan, hmem_x⟩


theorem shift_leading_aux_hformX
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
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
    (∀ (k : ℤ) (d : masterOrdinaryCoordinateSubgroup _),
      ((masterBorelRestrictionHom X.over I g) ((((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)) Slc).val)).coeff d)).1 =
        (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)) (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).1.choose_spec.unit) k).1.1 *
          localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k
            ((masterBorelRestrictionHom X.over I g) ((Inp).coeff (d - (⟨(0, ![k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)))).1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ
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
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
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
            degree) cQ)) (0, ∅))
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
              degree) cQ)) (0, ∅))).val) := by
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


theorem shift_leading_aux_hformZ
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
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
    (∀ (k : ℤ) (d : masterOrdinaryCoordinateSubgroup _),
      ((masterBorelRestrictionHom X.over I g) ((((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)) Slc).val)).coeff d)).2.1 =
        ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ)) (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.1.choose_spec.unit) k) * (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ)) (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.1.choose_spec.unit) (-k))).1.1 *
          localizedBorelTranslate (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun _ _ => rfl) k
            ((masterBorelRestrictionHom X.over I g) ((Inp).coeff (d - (⟨(0, ![0, k, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)))).2.1) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ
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
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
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
            degree) cQ)) (0, ∅))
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
              degree) cQ)) (0, ∅))).val) := by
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


theorem shift_leading_aux_hformXt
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
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
    (∀ (k : ℤ) (d : masterOrdinaryCoordinateSubgroup _),
      ((masterBorelRestrictionHom X.over I g) ((((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 k)) Slc).val)).coeff d)).2.2 =
        (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ)) (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.2.choose_spec.unit) (-k)).1.1 *
          localizedBorelTranslate (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun _ _ => rfl) k
            ((masterBorelRestrictionHom X.over I g) ((Inp).coeff d)).2.2) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ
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
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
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
            degree) cQ)) (0, ∅))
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
              degree) cQ)) (0, ∅))).val) := by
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


theorem shift_leading_aux_hcomp_pos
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
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
        (((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).2.1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).2.2 = (localizedLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) - embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 (masterExceptionalDivisorClass X.over I g))) * borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ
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
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
  -- The fundamental solution has leading term the identity, intertwining `P` with
  -- the rational bulk shift `𝒮`.
  have hQW := BlowupCoefficientRings.blowupFiberClasses_mem_qW (K := ℂ) ℂ X.over I r hr hcodim ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  have heff0 := shift_leading_aux_heff0 X I r hr hcodim g
  have hslice0 := shift_leading_aux_hslice0 X I r hr hcodim g ω degree bulk hbulk cQ hcQ
  have hvan_hmem := shift_leading_aux_hvan X I r hr hcodim g ω degree bulk hbulk cQ hcQ
  have hvan := hvan_hmem.1
  have hmem_x := hvan_hmem.2
  have hformX := shift_leading_aux_hformX X I r hr hcodim g ω degree bulk hbulk cQ hcQ
  have hformZ := shift_leading_aux_hformZ X I r hr hcodim g ω degree bulk hbulk cQ hcQ
  have hformXt := shift_leading_aux_hformXt X I r hr hcodim g ω degree bulk hbulk cQ hcQ
  have htrans0 : ∀ (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      (htriv : ∀ (t : ℂˣ) (x : Y), t • x = x) (k : ℤ),
      localizedBorelTranslate Y htriv k 0 = 0 :=
    fun Y _ _ _ htriv k => (trivialActionLocalizedHom_spec Y htriv).2.2.2.2.2.2 k
  have hmemZ : (0, ![0, 1, 0]) ∈
      (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1 := hQW.2
  have hvanX1 : (Inp).coeff
      (0 - (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)) = 0 := by
    rw [zero_sub]
    exact hvan (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _) hmem_x (by intro hd; have h2 := congrArg Subtype.val hd; have h3 := congrArg (fun p => p.2 0) h2; simp at h3) _
  have hvanZ1 : (Inp).coeff
      (0 - (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)) = 0 := by
    rw [zero_sub]
    exact hvan (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _) hmemZ (by intro hd; have h2 := congrArg Subtype.val hd; have h3 := congrArg (fun p => p.2 1) h2; simp at h3) _
  have hslice00 : (Inp).coeff 0 =
      borelLoopToRational ((ComplexPoint (masterEquivariantTarget X I).over)) CoeFP := by
    rw [← heff0]
    exact hslice0
  have hRestrXt : ∀ p : BorelLoopCohomologyRing
        (ComplexPoint (masterEquivariantTarget X I).over) ℂ,
      ((masterBorelRestrictionHom X.over I g)
        (borelLoopToRational ((ComplexPoint (masterEquivariantTarget X I).over)) p)).2.2 =
        borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
          ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp
            (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) p) := by
    intro p
    have happ := masterBorelRestrictionHom_apply X.over I g
      (borelLoopToRational ((ComplexPoint (masterEquivariantTarget X I).over)) p)
    rw [happ]
    dsimp only
    refine (localizedBorelPullback_borelLoopToRational
      (Point.continuousMap g.special) _ p).trans ?_
    refine congrArg (borelLoopToRational
      (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))) ?_
    refine (borelLoopPullback_eq_borelLoopMap _ _ p).trans ?_
    congr 1
    apply LinearMap.ext
    intro v
    exact (congrArg (fun t => t.2.2)
      (masterBorelRestriction_apply (R := ℂ) X.over I g v)).symm
  have hmultXt : ((iritaniChernMultiplier
      (R := Subring.center (LocalizedBorelLoopCohomology
        (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).2.2.2.choose_spec.unit)
      (-1)).1.1) =
      localizedLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) -
        embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            (masterExceptionalDivisorClass X.over I g)) := by
    rw [iritaniChernMultiplier_neg_one]
    have h1 : (((masterNormalFactors_central_and_isUnit X.over I r hr hcodim g 0).2.2.2.choose_spec.unit).1 :
        Subring.center (LocalizedBorelLoopCohomology
          (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ)) =
        ⟨masterNormalFactorXt X.over I g 0,
          (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g 0).2.2.2.choose⟩ :=
      IsUnit.unit_spec _
    have h2 := congrArg Subtype.val h1
    refine h2.trans ?_
    exact ((embedOrdinaryToLocalized_spec).2.2 X.over I g 0).trans (by
      simp only [Int.cast_zero, zero_smul, add_zero]
      abel)
  have hcompX1 : ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).1 = 0 := by
    have h := hformX 1 0
    rw [hvanX1, map_zero, Prod.fst_zero, htrans0 (ComplexPoint X.over) (fun t x => rfl) 1,
      mul_zero] at h
    exact h
  have hcompZ1 : ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).2.1 = 0 := by
    have h := hformZ 1 0
    rw [hvanZ1, map_zero, Prod.snd_zero, Prod.fst_zero,
      htrans0 (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun t x => rfl) 1,
      mul_zero] at h
    exact h
  have hcompXt1 : ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).2.2 =
      (localizedLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) -
        embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
          (DirectSum.of (fun k : ℕ =>
            ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
            (masterExceptionalDivisorClass X.over I g))) *
        borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
          (borelLoopLambdaTranslateNeg
            (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl)
            ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP)) := by
    have h := hformXt 1 0
    rw [hslice00, hRestrXt] at h
    refine h.trans ?_
    congr 1
    exact borelLoopToRational_localizedBorelTranslate_one (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) _
  exact ⟨hcompX1, hcompZ1, hcompXt1⟩

theorem shift_leading_aux_hcomp_neg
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
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
    (((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).1 = (-(localizedLambda (ComplexPoint X.over))) * borelLoopToRational (ComplexPoint X.over) (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)) ∧ ((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).2.1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).2.2 = 0) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ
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
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
  -- The fundamental solution has leading term the identity, intertwining `P` with
  -- the rational bulk shift `𝒮`.
  have hQW := BlowupCoefficientRings.blowupFiberClasses_mem_qW (K := ℂ) ℂ X.over I r hr hcodim ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩ g
  have heff0 := shift_leading_aux_heff0 X I r hr hcodim g
  have hslice0 := shift_leading_aux_hslice0 X I r hr hcodim g ω degree bulk hbulk cQ hcQ
  have hvan_hmem := shift_leading_aux_hvan X I r hr hcodim g ω degree bulk hbulk cQ hcQ
  have hvan := hvan_hmem.1
  have hmem_x := hvan_hmem.2
  have hformX := shift_leading_aux_hformX X I r hr hcodim g ω degree bulk hbulk cQ hcQ
  have hformZ := shift_leading_aux_hformZ X I r hr hcodim g ω degree bulk hbulk cQ hcQ
  have hformXt := shift_leading_aux_hformXt X I r hr hcodim g ω degree bulk hbulk cQ hcQ
  have htrans0 : ∀ (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
      (htriv : ∀ (t : ℂˣ) (x : Y), t • x = x) (k : ℤ),
      localizedBorelTranslate Y htriv k 0 = 0 :=
    fun Y _ _ _ htriv k => (trivialActionLocalizedHom_spec Y htriv).2.2.2.2.2.2 k
  have hmemZ : (0, ![0, 1, 0]) ∈
      (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).2.1.1 := hQW.2
  have hvanZneg : (Inp).coeff
      ((⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _) -
        (⟨(0, ![0, -1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)) = 0 := by
    convert hvan (⟨(0, ![1, -1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _) hQW.1
      (by intro hd; have h2 := congrArg Subtype.val hd; have h3 := congrArg (fun p => p.2 0) h2; simp at h3) _ using 2
    apply Subtype.ext
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp
    · fin_cases i <;> simp <;> norm_num
  have hvanXtneg : (Inp).coeff
      (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _) = 0 := by
    convert hvan (⟨(0, ![1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _) hmem_x
      (by intro hd; have h2 := congrArg Subtype.val hd; have h3 := congrArg (fun p => p.2 0) h2; simp at h3) _ using 2
    apply Subtype.ext
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp
    · fin_cases i <;> simp <;> norm_num
  have hslice00 : (Inp).coeff 0 =
      borelLoopToRational ((ComplexPoint (masterEquivariantTarget X I).over)) CoeFP := by
    rw [← heff0]
    exact hslice0
  have hRestr1 : ∀ p : BorelLoopCohomologyRing
        (ComplexPoint (masterEquivariantTarget X I).over) ℂ,
      ((masterBorelRestrictionHom X.over I g)
        (borelLoopToRational ((ComplexPoint (masterEquivariantTarget X I).over)) p)).1 =
        borelLoopToRational (ComplexPoint X.over) ((borelLoopMap ((AlgHom.fst ℂ (BorelCohomologyRing (ComplexPoint X.over) ℂ) ((BorelCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ) × (BorelCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ))).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) p) := by
    intro p
    have happ := masterBorelRestrictionHom_apply X.over I g
      (borelLoopToRational ((ComplexPoint (masterEquivariantTarget X I).over)) p)
    rw [happ]
    dsimp only
    refine (localizedBorelPullback_borelLoopToRational
      (Point.continuousMap g.infinityComponent) _ p).trans ?_
    refine congrArg (borelLoopToRational (ComplexPoint X.over)) ?_
    refine (borelLoopPullback_eq_borelLoopMap _ _ p).trans ?_
    congr 1
    apply LinearMap.ext
    intro v
    exact (congrArg Prod.fst (masterBorelRestriction_apply (R := ℂ) X.over I g v)).symm
  have hmultX : ((iritaniChernMultiplier
      (R := Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))
      (fun c => (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g c).1.choose_spec.unit)
      (-1)).1.1) = -(localizedLambda (ComplexPoint X.over)) := by
    rw [iritaniChernMultiplier_neg_one]
    have h1 : (((masterNormalFactors_central_and_isUnit X.over I r hr hcodim g 0).1.choose_spec.unit).1 :
        Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)) =
        ⟨masterNormalFactorX X.over 0,
          (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g 0).1.choose⟩ :=
      IsUnit.unit_spec _
    have h2 := congrArg Subtype.val h1
    refine h2.trans ?_
    exact (masterNormalFactorX_def X.over 0).trans (by simp)
  have hcompXneg : ((masterBorelRestrictionHom X.over I g)
      ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).1 =
      (-(localizedLambda (ComplexPoint X.over))) *
        borelLoopToRational (ComplexPoint X.over)
          (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl)
            ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)) := by
    have h := hformX (-1) (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)
    rw [sub_self, hslice00, hRestr1] at h
    refine h.trans ?_
    congr 1
    exact borelLoopToRational_localizedBorelTranslate_neg_one (ComplexPoint X.over) (fun t x => rfl) _
  have hcompZneg : ((masterBorelRestrictionHom X.over I g)
      ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).2.1 = 0 := by
    have h := hformZ (-1) (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)
    refine h.trans ?_
    rw [hvanZneg, map_zero, Prod.snd_zero, Prod.fst_zero,
      htrans0 (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun t x => rfl) (-1),
      mul_zero]
  have hcompXtneg : ((masterBorelRestrictionHom X.over I g)
      ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).2.2 = 0 := by
    have h := hformXt (-1) (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)
    refine h.trans ?_
    rw [hvanXtneg, map_zero, Prod.snd_zero, Prod.snd_zero,
      htrans0 (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) (-1),
      mul_zero]
  exact ⟨hcompXneg, hcompZneg, hcompXtneg⟩

theorem shift_leading_aux_hcomp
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
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
        (((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).2.1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).2.2 = (localizedLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) - embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 (masterExceptionalDivisorClass X.over I g))) * borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))) ∧ (((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).1 = (-(localizedLambda (ComplexPoint X.over))) * borelLoopToRational (ComplexPoint X.over) (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)) ∧ ((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).2.1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).2.2 = 0) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ
  refine ⟨?_, ?_⟩
  · exact shift_leading_aux_hcomp_pos X I r hr hcodim g ω degree bulk hbulk cQ hcQ
  · exact shift_leading_aux_hcomp_neg X I r hr hcodim g ω degree bulk hbulk cQ hcQ

theorem shift_leading_aux_final_pos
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
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
    ∀ (hconj1 : CoeffC (Pexp 1 InclC) = (Out1).coeff 0) (hconj2 : CoeffC (Pexp (-1) InclC) = (Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))
      (hcomp_pos : ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).2.1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).2.2 = (localizedLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) - embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 (masterExceptionalDivisorClass X.over I g))) * borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP)))
      (hcomp_neg : ((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).1 = (-(localizedLambda (ComplexPoint X.over))) * borelLoopToRational (ComplexPoint X.over) (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)) ∧ ((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).2.1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).2.2 = 0)
      (hrhs1 : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational F (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))) = (0, 0, (localizedLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) - embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 (masterExceptionalDivisorClass X.over I g))) * borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))
      (hrhs2 : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational F (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))))) = ((-(localizedLambda (ComplexPoint X.over))) * borelLoopToRational (ComplexPoint X.over) (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)), 0, 0)),
      (CoeffC (Pexp 1 InclC) = borelLoopToRational F (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP)))) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ _ _ _ _ _ _ _ _ _ _ hconj1 hconj2 hcomp_pos hcomp_neg hrhs1 hrhs2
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
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
  have hmain1 : CoeffC (Pexp 1 InclC) =
      borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))) := by
    have hinj : Function.Injective (masterBorelRestrictionHom X.over I g) :=
      (masterBorelRestrictionHom_bijective X.over I r hr hcodim g).injective
    apply hinj
    rw [hconj1]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (hcomp_pos).1.trans (congrArg Prod.fst hrhs1).symm
    · exact (hcomp_pos).2.1.trans (congrArg (fun t => t.2.1) hrhs1).symm
    · exact (hcomp_pos).2.2.trans (congrArg (fun t => t.2.2) hrhs1).symm
  exact hmain1

theorem shift_leading_aux_final_neg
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
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
    ∀ (hconj1 : CoeffC (Pexp 1 InclC) = (Out1).coeff 0) (hconj2 : CoeffC (Pexp (-1) InclC) = (Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))
      (hcomp_pos : ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).2.1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).2.2 = (localizedLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) - embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 (masterExceptionalDivisorClass X.over I g))) * borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP)))
      (hcomp_neg : ((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).1 = (-(localizedLambda (ComplexPoint X.over))) * borelLoopToRational (ComplexPoint X.over) (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)) ∧ ((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).2.1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).2.2 = 0)
      (hrhs1 : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational F (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))) = (0, 0, (localizedLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) - embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 (masterExceptionalDivisorClass X.over I g))) * borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))
      (hrhs2 : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational F (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))))) = ((-(localizedLambda (ComplexPoint X.over))) * borelLoopToRational (ComplexPoint X.over) (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)), 0, 0)),
      (CoeffC (Pexp (-1) InclC) = borelLoopToRational F (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)))) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ _ _ _ _ _ _ _ _ _ _ hconj1 hconj2 hcomp_pos hcomp_neg hrhs1 hrhs2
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
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
  have hmainm1 : CoeffC (Pexp (-1) InclC) =
      borelLoopToRational (ComplexPoint (masterEquivariantTarget X I).over) (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))) := by
    have hinj : Function.Injective (masterBorelRestrictionHom X.over I g) :=
      (masterBorelRestrictionHom_bijective X.over I r hr hcodim g).injective
    apply hinj
    rw [hconj2]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (hcomp_neg).1.trans (congrArg Prod.fst hrhs2).symm
    · exact (hcomp_neg).2.1.trans (congrArg (fun t => t.2.1) hrhs2).symm
    · exact (hcomp_neg).2.2.trans (congrArg (fun t => t.2.2) hrhs2).symm
  exact hmainm1

theorem shift_leading_aux_final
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
    ∀ cQ (hcQ : ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0),
      let Mop := (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I) (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g) (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk);
      let InclC := ((rationalBulkLatticeInclusion (ComplexPoint (masterEquivariantTarget X I).over) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree) cQ);
      let CoeFP := (gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ) (borelLoopIntegerGrading (ComplexPoint (masterEquivariantTarget X I).over)) (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅) cQ);
      let Pexp := (masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk);
      let Push := (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g);
      let CoeffC := (gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology (ComplexPoint (masterEquivariantTarget X I).over) ℂ) ⟨localizedBorelLoopDegree (ComplexPoint (masterEquivariantTarget X I).over) ℂ, localizedBorelLoopDegree_isInternal _ ℂ⟩ (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) (novikovCurveDegree (masterEquivariantTarget X I)) ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype) degree 0 (0, ∅));
      let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
      let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
      let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
    ∀ (hconj1 : CoeffC (Pexp 1 InclC) = (Out1).coeff 0) (hconj2 : CoeffC (Pexp (-1) InclC) = (Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))
      (hcomp_pos : ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).2.1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Out1).coeff 0)).2.2 = (localizedLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) - embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 (masterExceptionalDivisorClass X.over I g))) * borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP)))
      (hcomp_neg : ((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).1 = (-(localizedLambda (ComplexPoint X.over))) * borelLoopToRational (ComplexPoint X.over) (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)) ∧ ((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).2.1 = 0 ∧ ((masterBorelRestrictionHom X.over I g) ((Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _))).2.2 = 0)
      (hrhs1 : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational F (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))) = (0, 0, (localizedLambda (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) - embedOrdinaryToLocalized (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2 (masterExceptionalDivisorClass X.over I g))) * borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP))))
      (hrhs2 : ((masterBorelRestrictionHom X.over I g) (borelLoopToRational F (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP))))) = ((-(localizedLambda (ComplexPoint X.over))) * borelLoopToRational (ComplexPoint X.over) (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)), 0, 0)),
      (CoeffC (Pexp 1 InclC) = borelLoopToRational F (borelLoopMap Push.1 (borelLoopLambdaTranslateNeg (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (fun t x => rfl) ((borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap) CoeFP)))) ∧
      (CoeffC (Pexp (-1) InclC) = borelLoopToRational F (borelLoopMap Push.2.1 (borelLoopLambdaTranslate (ComplexPoint X.over) (fun t x => rfl) ((borelLoopMap ((AlgHom.fst ℂ _ _).comp (masterBorelRestriction (R := ℂ) X.over I g)).toLinearMap) CoeFP)))) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ _ _ _ _ _ _ _ _ _ _ hconj1 hconj2 hcomp_pos hcomp_neg hrhs1 hrhs2
  refine ⟨?_, ?_⟩
  · exact shift_leading_aux_final_pos X I r hr hcodim g ω degree bulk hbulk cQ hcQ hconj1 hconj2 hcomp_pos hcomp_neg hrhs1 hrhs2
  · exact shift_leading_aux_final_neg X I r hr hcodim g ω degree bulk hbulk cQ hcQ hconj1 hconj2 hcomp_pos hcomp_neg hrhs1 hrhs2
@[blueprint "master_fourier_homogeneous_input_shift_leading"]
theorem masterFourierHomogeneousInput_shift_leading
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
    ∀ cQ : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
        (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree,
      (∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0) →
      coeffC 0 (0, ∅) (P 1 (incl cQ)) =
        borelLoopToRational F (borelLoopMap push.1
          (borelLoopLambdaTranslateNeg _ (fun t x => rfl)
            (rXtloop (coeffP 0 (0, ∅) cQ)))) ∧
      coeffC 0 (0, ∅) (P (-1) (incl cQ)) =
        borelLoopToRational F (borelLoopMap push.2.1
          (borelLoopLambdaTranslate _ (fun t x => rfl)
            (rXloop (coeffP 0 (0, ∅) cQ)))) ∧
      ∀ n : ℤ, coeffP 0 (0, ∅) cQ ∈ borelLoopIntegerDegree (R := ℂ) F n →
        coeffC 0 (0, ∅) (P 1 (incl cQ)) ∈ localizedBorelLoopDegree F ℂ (n + 2) ∧
        coeffC 0 (0, ∅) (P (-1) (incl cQ)) ∈ localizedBorelLoopDegree F ℂ (n + 2) := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ cQ hcQ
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
  let Slc := (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅));
  let Out1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 1)) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Outm1 := ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) ((masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 (-1))) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅))).val);
  let Inp := (intoAmbientLocalizedGiventalSpace X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω) (masterRationalBulkSlice X I r hr hcodim g ω degree (Mop InclC) (0, ∅)));
  -- The fundamental solution has leading term the identity, intertwining `P` with
  -- the rational bulk shift `𝒮`.
  have hMcoeff : ∀ v : gradedNovikovBulkCompletion ℂ
        (LocalizedBorelLoopCohomology ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
        ⟨localizedBorelLoopDegree ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ,
          localizedBorelLoopDegree_isInternal _ ℂ⟩
        (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
        (novikovCurveDegree (masterEquivariantTarget X I))
        ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
        degree,
      gradedNovikovBulkCoeff ℂ
          (LocalizedBorelLoopCohomology ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
          ⟨localizedBorelLoopDegree ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ,
            localizedBorelLoopDegree_isInternal _ ℂ⟩
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (novikovCurveDegree (masterEquivariantTarget X I))
          ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
          degree 0 (0, ∅)
          ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
            (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
            (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) v) =
        gradedNovikovBulkCoeff ℂ
          (LocalizedBorelLoopCohomology ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
          ⟨localizedBorelLoopDegree ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ,
            localizedBorelLoopDegree_isInternal _ ℂ⟩
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (novikovCurveDegree (masterEquivariantTarget X I))
          ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
          degree 0 (0, ∅) v := by
    intro v
    exact equivariantFundamentalSolutionOperator_coeff_zero X I r hr hcodim g ω degree bulk hbulk v
  -- `M (P k x) = 𝒮 k (M x)`, hence the leading coefficients agree.
  have hlead : ∀ k : ℤ, ∀ x, gradedNovikovBulkCoeff ℂ
          (LocalizedBorelLoopCohomology ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
          ⟨localizedBorelLoopDegree ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ,
            localizedBorelLoopDegree_isInternal _ ℂ⟩
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (novikovCurveDegree (masterEquivariantTarget X I))
          ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
          degree 0 (0, ∅)
          (Pexp k x) =
        gradedNovikovBulkCoeff ℂ
          (LocalizedBorelLoopCohomology ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
          ⟨localizedBorelLoopDegree ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ,
            localizedBorelLoopDegree_isInternal _ ℂ⟩
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (novikovCurveDegree (masterEquivariantTarget X I))
          ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
          degree 0 (0, ∅)
          ((masterRationalBulkShift X I r hr hcodim g ω degree k)
            ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
              (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
              (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) x)) := by
    intro k x
    have h1 := hMcoeff (Pexp k x)
    rw [← h1]
    congr 1
    -- unfolding the conjugated shift: `M (M⁻¹ (𝒮 (M x))) = 𝒮 (M x)`
    show (@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
        (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
        (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk)
        (Pexp k x) =
      (masterRationalBulkShift X I r hr hcodim g ω degree k)
        ((@equivariantFundamentalSolutionOperator (masterEquivariantTarget X I)
          (masterTargetModObj g) (masterTargetMulAction g) (masterTarget_continuousSMul g)
          (masterTarget_action_coordinates g) ω degree (fun a => bulk a) hbulk) x)
    rw [← equivariantFundamentalSolutionEquiv_apply, ← equivariantFundamentalSolutionEquiv_apply,
      masterConjugatedRationalBulkShift_apply]
    simp
  -- Coefficient formula for the rational bulk shift at the zero class.
  have hspec : ∀ (k : ℤ) (w : gradedNovikovBulkCompletion ℂ
        (LocalizedBorelLoopCohomology ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
        ⟨localizedBorelLoopDegree ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ,
          localizedBorelLoopDegree_isInternal _ ℂ⟩
        (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
        (novikovCurveDegree (masterEquivariantTarget X I))
        ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
        degree),
      gradedNovikovBulkCoeff ℂ
          (LocalizedBorelLoopCohomology ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ)
          ⟨localizedBorelLoopDegree ((ComplexPoint (masterEquivariantTarget X I).over)) ℂ,
            localizedBorelLoopDegree_isInternal _ ℂ⟩
          (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap)
          (novikovCurveDegree (masterEquivariantTarget X I))
          ((ampleCurveEnergy (masterEquivariantTarget X I).structureMap ω).comp
            (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap).subtype)
          degree 0 (0, ∅)
          ((masterRationalBulkShift X I r hr hcodim g ω degree k) w) =
        ((iritaniGiventalShift X.over I r hr hcodim g (masterBlowup_left X.over I ▸ ω)
          ((masterCurveCoordinates X.over I r hr hcodim g).symm
            (MasterCurveCoordinate.mk 0 0 0 k))
          (masterRationalBulkSlice X I r hr hcodim g ω degree w (0, ∅))).val).coeff
          (masterEffectiveOrdinaryCoordinate X I r hr hcodim g 0 +
            (⟨(0, ![min 0 k, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _)) := by
    intro k w
    exact (MasterRationalBulkShiftSpec_def X I r hr hcodim g ω degree k _).mp
      (masterRationalBulkShift_coefficients X I r hr hcodim g ω degree k) w 0 (0, ∅)
  -- The zero coefficient of `M (incl cQ)` is the denominator-one image of `c`.
  have heff0 : masterEffectiveOrdinaryCoordinate X I r hr hcodim g 0 = 0 := by
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    apply Subtype.ext
    rw [masterEffectiveOrdinaryCoordinate_val]
    simp only [ZeroMemClass.coe_zero]
    exact (congrArg _ (map_zero _)).trans (map_zero _)
  have hidx1 : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g 0) +
      (⟨(0, ![min 0 1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _) = 0 := by
    rw [heff0, zero_add]
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [show min (0 : ℤ) 1 = 0 from by decide]
  have hconj1 : CoeffC (Pexp 1 InclC) = (Out1).coeff 0 :=
    (hlead 1 InclC).trans ((hspec 1 (Mop InclC)).trans (congrArg (fun d => (Out1).coeff d) hidx1))
  have hidxm1 : (masterEffectiveOrdinaryCoordinate X I r hr hcodim g 0) +
      (⟨(0, ![min 0 (-1), 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _) = (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _) := by
    rw [heff0, zero_add]
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => ?_)
    fin_cases i <;> simp [show min (0 : ℤ) (-1) = -1 from by decide]
  have hconj2 : CoeffC (Pexp (-1) InclC) = (Outm1).coeff (⟨(0, ![-1, 0, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup _) :=
    (hlead (-1) InclC).trans ((hspec (-1) (Mop InclC)).trans (congrArg (fun d => (Outm1).coeff d) hidxm1))
  have hR := shift_leading_aux_rhs X I r hr hcodim g ω degree bulk hbulk cQ hcQ
  have hCP := shift_leading_aux_final X I r hr hcodim g ω degree bulk hbulk cQ hcQ hconj1 hconj2
    (shift_leading_aux_hcomp X I r hr hcodim g ω degree bulk hbulk cQ hcQ).1
    (shift_leading_aux_hcomp X I r hr hcodim g ω degree bulk hbulk cQ hcQ).2 hR.1 hR.2
   
  refine ⟨hCP.1, hCP.2, ?_⟩
  exact shift_leading_aux_homog X I r hr hcodim g ω degree bulk hbulk cQ hcQ hCP.1 hCP.2

end HodgeAtoms
