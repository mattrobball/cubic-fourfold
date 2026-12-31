module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.shift_leading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_leading
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.shift_generation
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.loop_linear_maps.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.loop_surjective
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.map
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.blowup_fourier_isomorphism.kirwan_kernel_shift_generation.actual_kirwan_kernel_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4_public.gradedNovikovBulkCompletion.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.kernel_generation_hS
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.kernel_generation_hE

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

theorem kernelGeneration_hShE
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
    let ρ := masterBorelRestriction (R := ℂ) X.over I g
    let rXloop : BorelLoopCohomologyRing F ℂ →
        BorelLoopCohomologyRing (ComplexPoint X.over) ℂ :=
      borelLoopMap ((AlgHom.fst ℂ _ _).comp ρ).toLinearMap
    let rXtloop : BorelLoopCohomologyRing F ℂ →
        BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ :=
      borelLoopMap ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap
    let push := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
    let exc := masterBorelExceptionalGysinPullback X.over
      ⟨inferInstance, inferInstance⟩ I r hr hcodim g h
    let xOrb : masterOrdinaryCoordinateSubgroup N₁[X.over] := ⟨(0, ![1, 0, 0]), rfl⟩
    let yOrb : masterOrdinaryCoordinateSubgroup N₁[X.over] := ⟨(0, ![0, 1, 0]), rfl⟩
    let κ := masterKirwanMapTotal X.over I g h
    let co : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
          (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree →ₗ[ℂ]
        BorelLoopCohomologyRing F ℂ :=
      gradedNovikovBulkCoeff ℂ (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F)
        D (novikovCurveDegree W) wt degree 0 (0, ∅)
    let con : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
          (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree → Prop :=
      fun c => ∀ q mb, (q ≠ 0 ∨ mb ≠ (0, ∅)) → coeffP q mb c = 0
    let LTm : gradedNovikovBulkCompletion ℂ (LocalizedBorelLoopCohomology F ℂ) LGrading
          D (novikovCurveDegree W) wt degree →ₗ[ℂ] LocalizedBorelLoopCohomology F ℂ :=
      gradedNovikovBulkCoeff ℂ (LocalizedBorelLoopCohomology F ℂ) LGrading
        D (novikovCurveDegree W) wt degree 0 (0, ∅)
    let P₁m : BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ →ₗ[ℂ]
          LocalizedBorelLoopCohomology F ℂ :=
      (borelLoopToRational F).comp (borelLoopMapLM push.1)
    let P₂m : BorelLoopCohomologyRing (ComplexPoint X.over) ℂ →ₗ[ℂ]
          LocalizedBorelLoopCohomology F ℂ :=
      (borelLoopToRational F).comp (borelLoopMapLM push.2.1)
    let P₃m : BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ →ₗ[ℂ]
          LocalizedBorelLoopCohomology F ℂ :=
      (borelLoopToRational F).comp (borelLoopMapLM push.2.2)
    let R₁m : BorelLoopCohomologyRing F ℂ →ₗ[ℂ]
          BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ :=
      borelLoopMapLM ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap
    let R₂m : BorelLoopCohomologyRing F ℂ →ₗ[ℂ]
          BorelLoopCohomologyRing (ComplexPoint X.over) ℂ :=
      borelLoopMapLM ((AlgHom.fst ℂ _ _).comp ρ).toLinearMap
    let t₁m : BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ →ₗ[ℂ]
          BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) ℂ :=
      borelLoopLambdaTranslateNegLM _ (fun t x => rfl)
    let t₂m : BorelLoopCohomologyRing (ComplexPoint X.over) ℂ →ₗ[ℂ]
          BorelLoopCohomologyRing (ComplexPoint X.over) ℂ :=
      borelLoopLambdaTranslateLM _ (fun t x => rfl)
    let t₃m : BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ →ₗ[ℂ]
          BorelLoopCohomologyRing (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ :=
      borelLoopLambdaTranslateLM _ (fun t x => rfl)
    let Rel : gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
          (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree →
        gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ)
          (borelLoopIntegerGrading F) D (novikovCurveDegree W) wt degree → Prop :=
      fun c s => ∃ gam : BorelLoopCohomologyRing
          (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ,
        ∃ α : BorelLoopCohomologyRing (ComplexPoint X.over) ℂ,
          coeffP 0 (0, ∅) c = borelLoopMap exc gam ∧
          (∀ (q : D) mb,
            (∀ q' : D, masterEffectiveOrdinaryCoordinate X I r hr hcodim g q ≠
              masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' + (xOrb - yOrb)) →
            coeffC q mb (P (-1) (incl c)) = 0) ∧
          (∀ (q' : D) mb (q : D),
            masterEffectiveOrdinaryCoordinate X I r hr hcodim g q =
              masterEffectiveOrdinaryCoordinate X I r hr hcodim g q' + (xOrb - yOrb) →
            coeffC q mb (P (-1) (incl c)) = borelLoopToRational F (coeffP q' mb s)) ∧
          coeffP 0 (0, ∅) s =
            borelLoopMap push.2.2 (borelLoopLambdaTranslate _ (fun t x => rfl) gam) +
            borelLoopMap push.2.1 α
    ((∀ c, con c → LTm (P 1 (incl c)) =
        P₁m (t₁m (R₁m (co c))) ∧
      LTm (P (-1) (incl c)) =
        P₂m (t₂m (R₂m (co c)))) ∧
     ∀ u, ∃ c, con c ∧ ∃ s α, Rel c s ∧
      co s = (borelLoopMapLM push.2.2) (t₃m u) + (borelLoopMapLM push.2.1) α) := by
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
  intro W F D wt LGrading incl P coeffC coeffP ρ rXloop rXtloop push exc xOrb yOrb κ
    co con LTm P₁m P₂m P₃m R₁m R₂m t₁m t₂m t₃m Rel
  have eLTm : ∀ u, LTm u = coeffC 0 (0, ∅) u := fun u => rfl
  have eco : ∀ c, co c = coeffP 0 (0, ∅) c := fun c => rfl
  have eP₁m : ∀ u, P₁m u = borelLoopToRational F (borelLoopMap push.1 u) := fun u =>
    congrArg (borelLoopToRational F) (borelLoopMapLM_apply push.1 u)
  have eP₂m : ∀ u, P₂m u = borelLoopToRational F (borelLoopMap push.2.1 u) := fun u =>
    congrArg (borelLoopToRational F) (borelLoopMapLM_apply push.2.1 u)
  have eP₃m : ∀ u, P₃m u = borelLoopToRational F (borelLoopMap push.2.2 u) := fun u =>
    congrArg (borelLoopToRational F) (borelLoopMapLM_apply push.2.2 u)
  have eR₁m : ∀ u, R₁m u = borelLoopMap
      ((AlgHom.snd ℂ _ _).comp ((AlgHom.snd ℂ _ _).comp ρ)).toLinearMap u := fun u =>
    borelLoopMapLM_apply _ u
  have eR₂m : ∀ u, R₂m u = borelLoopMap ((AlgHom.fst ℂ _ _).comp ρ).toLinearMap u :=
    fun u => borelLoopMapLM_apply _ u
  have et₁m : ∀ u, t₁m u = borelLoopLambdaTranslateNeg _ (fun t x => rfl) u := fun u =>
    borelLoopLambdaTranslateNegLM_apply _ _ u
  have et₂m : ∀ u, t₂m u = borelLoopLambdaTranslate _ (fun t x => rfl) u := fun u =>
    borelLoopLambdaTranslateLM_apply _ _ u
  have et₃m : ∀ u, t₃m u = borelLoopLambdaTranslate _ (fun t x => rfl) u := fun u =>
    borelLoopLambdaTranslateLM_apply _ _ u
  refine ⟨fun c hc => ?_, fun u => ?_⟩
  · have h2 := kernelGeneration_hS X I r hr hcodim g ω degree bulk hbulk c hc
    constructor
    · rw [eLTm, eP₁m, et₁m, eR₁m, eco]
      exact h2.1
    · rw [eLTm, eP₂m, et₂m, eR₂m, eco]
      exact h2.2
  · obtain ⟨cQ, hcQ, hcQc, s, α, hdiv, hquot, hLTs⟩ := kernelGeneration_hE X I r hr hcodim g h ω degree bulk hbulk u
    refine ⟨cQ, hcQ, s, α, ⟨u, α, hcQc, hdiv, hquot, hLTs⟩, ?_⟩
    rw [eco, et₃m]
    exact hLTs.trans (congrArg₂ (· + ·) (borelLoopMapLM_apply push.2.2 _)
      (borelLoopMapLM_apply push.2.1 α)).symm

end HodgeAtoms
