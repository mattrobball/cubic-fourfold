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
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading.exact_alpha
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading.leading_restrictions
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading.shifted_coefficient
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

/-- Exceptional leading term of the inverse conjugated shift in the numerical
completion. For every `γ ∈ H_T^*(Z)[z]` there is a constant `cQ` (supported at
the zero curve class and trivial bulk monomial, with leading coefficient
`ĵ_*π̂^*γ`) such that `P(-1)(incl cQ)` is divisible by the monomial `x·y⁻¹`:
all its coefficients at curve classes `q` outside `(x − y) + D` (read through
`masterEffectiveOrdinaryCoordinate`) vanish, and its quotient `s` has
coefficients `coeffP q' mb s` equal to the coefficients of `P(-1)(incl cQ)` at
the classes above `q'`. The quotient has leading term
`i_{Z×ℙ¹*}(pr₁^* e^{z∂λ} γ) + i_X* α` for some `α`, the two summands being the
third and second components of `masterBorelSupportGysin` extended
coefficientwise in `z`. Here `P(k)` is `masterConjugatedRationalBulkShift`
(so `P(-1)` includes the factor `x`), `incl` is
`rationalBulkLatticeInclusion`, and `x`, `y` are the ordinary-coordinate
monomials `(0, ![1,0,0])` and `(0, ![0,1,0])`. -/
@[blueprint "master_fourier_homogeneous_input_exceptional_leading"]
theorem masterFourierHomogeneousInput_exceptional_leading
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
    ∀ gam : BorelLoopCohomologyRing
        (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ,
      ∃ cQ : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
          (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree,
        (∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb cQ = 0) ∧
        coeffP 0 (0, ∅) cQ = borelLoopMap exc gam ∧
        ∃ s : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
            (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree,
          ∃ α : BorelLoopCohomologyRing (ComplexPoint X.over) ℂ,
            (∀ (q : D) mb,
              (∀ q' : D, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q ≠
                masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' + (xOrb - yOrb)) →
              coeffC q mb (P (-1) (incl cQ)) = 0) ∧
            (∀ (q' : D) mb (q : D),
              masterEffectiveOrdinaryCoordinate X I r hr hcodim g q =
                masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' + (xOrb - yOrb) →
              coeffC q mb (P (-1) (incl cQ)) =
                borelLoopToRational F (coeffP q' mb s)) ∧
            coeffP 0 (0, ∅) s =
              borelLoopMap push.2.2 (borelLoopLambdaTranslate _ (fun t x => rfl) gam) +
              borelLoopMap push.2.1 α := by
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
  intro W F D wt LGrading incl P coeffC coeffP push exc xOrb yOrb gam
  obtain ⟨cQ, hcQsupp, hcQcoeff⟩ := gradedNovikovBulkCompletion_exists_single ℂ
    (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt
    degree 0 (0, ∅) (borelLoopMap exc gam)
  obtain ⟨-, t, ht⟩ := (iritaniShiftPreservation X I r hr hcodim g ω degree bulk hbulk).2.2 cQ
  have heffadd := masterEffectiveOrdinaryCoordinate_add X I r hr hcodim g
  have heffinj := masterEffectiveOrdinaryCoordinate_injective X I r hr hcodim g
  obtain ⟨⟨qxy, hqxy⟩, qy, hqy⟩ := masterEffectiveOrdinaryCoordinate_exists_fibre X I r hr hcodim g
  obtain ⟨s, hs⟩ : ∃ s, ∀ (q : D) mb, coeffP q mb s = coeffP (q + qxy) mb t :=
    gradedNovikovBulkCompletion_exists_shift ℂ (borelLoopIntegerGrading F) (novikovCurveDegree W)
      wt degree qxy t
  have hinclcoeff : ∀ (q : D) (mb : ({a : Index // Even (degree a)} →₀ ℕ) ×
      Finset {a : Index // Odd (degree a)}), coeffC q mb (incl t) =
      borelLoopToRational F (coeffP q mb t) := by
    intro q mb
    simp only [coeffC, coeffP, incl]
    rw [rationalBulkLatticeInclusion_eq_map, gradedNovikovBulkMap_coeff]
  have hnxy' : masterEffectiveOrdinaryCoordinate X I r hr hcodim g qxy = xOrb - yOrb := hqxy
  have htri := exceptional_leading_aux_support X I r hr hcodim g h ω degree bulk hbulk gam cQ t
    hcQsupp hcQcoeff ht
  have hi : ∀ (q : D) (mb), (∀ q' : D, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q ≠
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' + (xOrb - yOrb)) →
      coeffC q mb ((masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk)
        (-1) (incl cQ)) = 0 := by
    intro q mb hcond
    rw [← ht]
    exact htri q mb hcond
  have hii : ∀ (q' : D) (mb) (q : D),
      masterEffectiveOrdinaryCoordinate X I r hr hcodim g q =
        masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' + (xOrb - yOrb) →
      coeffC q mb ((masterConjugatedRationalBulkShift X I r hr hcodim g ω degree bulk hbulk)
        (-1) (incl cQ)) = borelLoopToRational F (coeffP q' mb s) := by
    intro q' mb q hq'
    have hqq : q = q' + qxy := by
      apply heffinj
      rw [hq', heffadd, hnxy']
    rw [← ht, hinclcoeff, hqq, hs q' mb]
  have hp := exceptional_leading_aux_leading_coefficient X I r hr hcodim g h ω degree bulk hbulk
    gam cQ t s qxy hcQsupp hcQcoeff ht hnxy' hs
  have hZcomp := exceptional_leading_aux_center_restriction X I r hr hcodim g h ω degree bulk
    hbulk gam cQ (coeffP 0 (0, ∅) s) hcQsupp hcQcoeff hp
  have hXtcomp := exceptional_leading_aux_special_restriction X I r hr hcodim g h ω degree bulk
    hbulk cQ (coeffP 0 (0, ∅) s) hcQsupp hp
  have hRestr := exceptional_leading_aux_restriction_components X I r hr hcodim g h ω degree bulk
    hbulk
  have hZloop : borelLoopMap ((AlgHom.fst ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp
      (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap (coeffP 0 (0, ∅) s) =
    borelLoopMap ((AlgHom.fst ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp
      (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap
      (borelLoopMap push.2.2 (borelLoopLambdaTranslate (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun t x => rfl) gam)) := by
    refine borelLoopToRational_injective _ (fun t x => rfl) ?_
    exact ((congrArg (fun t => t.2.1) (hRestr _)).symm.trans hZcomp).trans
      (congrArg (fun t => t.2.1) (hRestr _))
  have hXtloop : borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp
      (masterBorelRestriction (R := ℂ) X.over I g))).toLinearMap (coeffP 0 (0, ∅) s) = 0 := by
    refine borelLoopToRational_injective _ (fun t x => rfl) ?_
    exact ((congrArg (fun t => t.2.2) (hRestr _)).symm.trans hXtcomp).trans
      (map_zero (borelLoopToRational (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))).symm
  obtain ⟨α, hα⟩ := exceptional_leading_aux_exact_alpha X I r hr hcodim g (borelLoopLambdaTranslate (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (fun t x => rfl) gam)
    (coeffP 0 (0, ∅) s) hZloop hXtloop
  exact ⟨cQ, hcQsupp, hcQcoeff, s, α, hi, hii, hα⟩

end HodgeAtoms
