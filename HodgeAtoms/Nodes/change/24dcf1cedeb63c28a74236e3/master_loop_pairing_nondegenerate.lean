module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573.novikov_coefficient_range
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_bulk_pairing_constant_detection
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».loop_pairing_constant_coefficient
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_loop_pairing_public.MasterCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_loop_pairing_public.MasterCohomology

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

open EquivariantLoop
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (gKir : degenerationGeometry X.over I
    ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
  (ω : AmpleRealDivisorClass (DeformationCenter[X.over,I]).blowUp)
  (d : {a : ℕ // 0 < a} → ℕ)

/-- The extended pairing is nondegenerate. -/
@[blueprint "master_loop_pairing_nondegenerate"]
theorem masterLoopPoincarePairing_nondegenerate :
    (masterLoopPoincarePairing X I r hr hcodim gKir ω d).Nondegenerate := by
  letI := masterTorusAction X I gKir
  letI := masterTorusAction_continuousSMul X I gKir
  letI : IsProper ((DeformationCenter[X.over,I]).blowUpπ ≫ (X.over ⊗ Pline).hom) :=
    letI := masterTarget_isProper X I
    masterBlowup_blowUpπ_comp_hom_isProper X.over I
  have hfin : ∀ t : ℝ, {β : masterEffectiveMonoid X I | masterCurveEnergy X I ω β < t}.Finite := by
    exact (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite
      ((DeformationCenter[X.over,I]).blowUpπ ≫ (X.over ⊗ Pline).hom) ω).2
  have hinj := (laurentNovikovCoefficient_injective_and_range
    (ComplexPoint (masterTarget X I)) d (masterCurveDegree X I r hr hcodim gKir)
    (masterCurveEnergy X I ω) hfin).1
  letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
  letI : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
  letI : SmoothOfRelativeDimension (masterTargetDimension X I) (masterTarget X I).hom :=
    masterTarget_smooth_dimension X I
  have hStage : BorelStageComplexManifolds (ComplexPoint (masterTarget X I))
      (masterTargetDimension X I) := masterTarget_borelStage_dimension X I r hr hcodim gKir
  have hdetect : ∀ c : borelBulkCompletion (ComplexPoint (masterTarget X I)) d,
      ((∀ α : MasterCohomology X I gKir,
        completedBorelPoincarePairing (masterTargetDimension X I) hStage d c
          (borelBulkConstant (ComplexPoint (masterTarget X I)) d α) = 0) → c = 0) ∧
      ((∀ α : MasterCohomology X I gKir,
        completedBorelPoincarePairing (masterTargetDimension X I) hStage d
          (borelBulkConstant (ComplexPoint (masterTarget X I)) d α) c = 0) → c = 0) := by
    exact masterBulkPairing_constant_detection X I r hr hcodim gKir d
  have halg : ∀ (x : gradedLaurentNovikovCompletion (ComplexPoint (masterTarget X I)) d
        (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω))
      (β : masterEffectiveMonoid X I) (n : ℤ) (α : MasterCohomology X I gKir),
      (laurentNovikovCoefficient PUnit.{1} d (masterCurveDegree X I r hr hcodim gKir)
        (masterCurveEnergy X I ω) β
        (masterLoopPoincarePairing X I r hr hcodim gKir ω d x
          (masterLoopMonomial X I r hr hcodim gKir ω d 0 0 α))).coeff n =
      completedBorelPoincarePairing (masterTargetDimension X I) hStage d
        ((laurentNovikovCoefficient (ComplexPoint (masterTarget X I)) d
          (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω) β x).coeff n)
        (borelBulkConstant (ComplexPoint (masterTarget X I)) d α) ∧
      (laurentNovikovCoefficient PUnit.{1} d (masterCurveDegree X I r hr hcodim gKir)
        (masterCurveEnergy X I ω) β
        (masterLoopPoincarePairing X I r hr hcodim gKir ω d
          (masterLoopMonomial X I r hr hcodim gKir ω d 0 0 α) x)).coeff n =
      completedBorelPoincarePairing (masterTargetDimension X I) hStage d
        (borelBulkConstant (ComplexPoint (masterTarget X I)) d α)
        ((laurentNovikovCoefficient (ComplexPoint (masterTarget X I)) d
          (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω) β x).coeff n) := by
    intro x β n α
    have h := loopPairing_constant_coefficient (masterTargetDimension X I) hStage d
      (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω)
      (masterCurveEnergy_nonneg X I ω) x β n α
    simpa only [masterLoopPoincarePairing_eq_loop X I r hr hcodim gKir ω d hStage,
      masterLoopMonomial_eq, LinearMap.comp_apply] using h
  constructor
  · intro x hx
    apply hinj
    funext β
    have htest : ∀ α : MasterCohomology X I gKir,
        masterLoopPoincarePairing X I r hr hcodim gKir ω d x
          (masterLoopMonomial X I r hr hcodim gKir ω d 0 0 α) = 0 := by
      intro α
      exact hx _
    have hcoeff : laurentNovikovCoefficient (ComplexPoint (masterTarget X I)) d
        (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω) β x = 0 := by
      apply HahnSeries.ext
      funext n
      simp only [HahnSeries.coeff_zero]
      have htest_coeff : ∀ α : MasterCohomology X I gKir,
          (laurentNovikovCoefficient PUnit.{1} d (masterCurveDegree X I r hr hcodim gKir)
            (masterCurveEnergy X I ω) β
            (masterLoopPoincarePairing X I r hr hcodim gKir ω d x
              (masterLoopMonomial X I r hr hcodim gKir ω d 0 0 α))).coeff n = 0 := by
        intro α
        rw [htest α, map_zero, HahnSeries.coeff_zero]
      apply (hdetect _).1
      intro α
      rw [← (halg x β n α).1]
      exact htest_coeff α
    simpa only [map_zero] using hcoeff
  · intro x hx
    apply hinj
    funext β
    have htest : ∀ α : MasterCohomology X I gKir,
        masterLoopPoincarePairing X I r hr hcodim gKir ω d
          (masterLoopMonomial X I r hr hcodim gKir ω d 0 0 α) x = 0 := by
      intro α
      exact hx _
    have hcoeff : laurentNovikovCoefficient (ComplexPoint (masterTarget X I)) d
        (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω) β x = 0 := by
      apply HahnSeries.ext
      funext n
      simp only [HahnSeries.coeff_zero]
      have htest_coeff : ∀ α : MasterCohomology X I gKir,
          (laurentNovikovCoefficient PUnit.{1} d (masterCurveDegree X I r hr hcodim gKir)
            (masterCurveEnergy X I ω) β
            (masterLoopPoincarePairing X I r hr hcodim gKir ω d
              (masterLoopMonomial X I r hr hcodim gKir ω d 0 0 α) x)).coeff n = 0 := by
        intro α
        rw [htest α, map_zero, HahnSeries.coeff_zero]
      apply (hdetect _).2
      intro α
      rw [← (halg x β n α).2]
      exact htest_coeff α
    simpa only [map_zero] using hcoeff

end HodgeAtoms
