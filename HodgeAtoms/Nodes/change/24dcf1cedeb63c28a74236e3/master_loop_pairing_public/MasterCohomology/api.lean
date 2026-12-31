module

public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_loop_pairing_public.MasterCohomology
import all HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_loop_pairing_public.MasterCohomology
import all HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».loop_poincare_pairing_public.loopLaurentPoincarePairing
public import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target
public import HodgeConjecture.Definitions.Topology.Dimension.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj AlgebraicGeometry

namespace HodgeAtoms

open EquivariantLoop NativeFilteredGradedModuleCompletion
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

set_option quotPrecheck false
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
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

/-- The canonical master dimension is the topological dimension of the target. -/
theorem masterTargetDimension_eq :
    letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
    masterTargetDimension X I = TopologicalSpace.dim (masterTarget X I).left := by
  rfl

/-- The master target is smooth in its stated complex dimension. -/
theorem masterTarget_smooth_dimension :
    letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
    letI : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
    SmoothOfRelativeDimension (masterTargetDimension X I) (masterTarget X I).hom := by
  letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
  letI : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
  unfold masterTargetDimension
  exact SmoothOfRelativeDimension.of_isIntegral (masterTarget X I).hom

include r hr hcodim in
/-- The Borel stages of the master target have its canonical complex dimension. -/
theorem masterTarget_borelStage_dimension :
    letI := masterTorusAction X I gKir
    letI := masterTorusAction_continuousSMul X I gKir
    letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
    letI : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
    letI : SmoothOfRelativeDimension (masterTargetDimension X I)
      (masterTarget X I).hom := by
          rw [masterTargetDimension_eq X I]
          exact SmoothOfRelativeDimension.of_isIntegral (masterTarget X I).hom
    BorelStageComplexManifolds (ComplexPoint (masterTarget X I)) (masterTargetDimension X I) := by
  letI := masterTorusAction X I gKir
  letI := masterTorusAction_continuousSMul X I gKir
  letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
  letI : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
  letI : SmoothOfRelativeDimension (masterTargetDimension X I)
      (masterTarget X I).hom := by
          rw [masterTargetDimension_eq X I]
          exact SmoothOfRelativeDimension.of_isIntegral (masterTarget X I).hom
  obtain ⟨m, hs, hStage⟩ := masterTarget_borelStage X I r hr hcodim gKir
  have hm : m = masterTargetDimension X I := by
    rw [masterTargetDimension_eq X I]
    exact (@SmoothOfRelativeDimension.dim_eq _ (masterTarget X I).hom _ _ m hs).symm
  subst hm
  exact hStage

/-- The master pairing is the Laurent loop pairing of its target. -/
theorem masterLoopPoincarePairing_eq_loop :
    letI := masterTorusAction X I gKir
    letI := masterTorusAction_continuousSMul X I gKir
    letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
    letI : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
    letI : SmoothOfRelativeDimension (masterTargetDimension X I) (masterTarget X I).hom :=
      by
        unfold masterTargetDimension
        exact SmoothOfRelativeDimension.of_isIntegral (masterTarget X I).hom
    ∀ hStage : BorelStageComplexManifolds (ComplexPoint (masterTarget X I))
        (masterTargetDimension X I),
    masterLoopPoincarePairing X I r hr hcodim gKir ω d =
      loopLaurentPoincarePairing (masterTargetDimension X I) hStage d
        (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω)
        (masterCurveEnergy_nonneg X I ω) := by
  intro hStage
  rfl

/-- The master homogeneous piece is the corresponding Laurent-Novikov completion piece. -/
theorem masterLoopPiece_eq_completion (w : ℤ) :
    masterLoopPiece X I r hr hcodim gKir ω d w =
      (letI := masterTorusAction X I gKir
       letI := masterTorusAction_continuousSMul X I gKir
       piece (laurentNovikovDegreePiece (ComplexPoint (masterTarget X I)) d
           (masterCurveDegree X I r hr hcodim gKir))
         (laurentNovikovEnergyFiltration (ComplexPoint (masterTarget X I)) d
           (masterCurveEnergy X I ω))
         (laurentNovikovEnergyFiltration_antitone _ d (masterCurveEnergy X I ω)) w) := by
  rfl

/-- The master loop pairing is the completed Laurent-Novikov convolution of its coefficient pairing. -/
theorem masterLoopPoincarePairing_eq_convolution :
    letI := masterTorusAction X I gKir
    letI := masterTorusAction_continuousSMul X I gKir
    letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
    letI : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
    letI : SmoothOfRelativeDimension (masterTargetDimension X I)
        (masterTarget X I).hom := by
          rw [masterTargetDimension_eq X I]
          exact SmoothOfRelativeDimension.of_isIntegral (masterTarget X I).hom
    masterLoopPoincarePairing X I r hr hcodim gKir ω d =
      completedLaurentNovikovConvolution (masterCurveDegree X I r hr hcodim gKir)
        (masterCurveEnergy X I ω) (masterCurveEnergy_nonneg X I ω)
        (completedBorelPoincarePairing (masterTargetDimension X I) (masterTarget_borelStage_dimension X I r hr hcodim gKir) d)
        (-(2 * masterTargetDimension X I))
        (completedBorelPoincarePairing_mem (masterTargetDimension X I) (masterTarget_borelStage_dimension X I r hr hcodim gKir) d) := by
  rfl

/-- The master source pairing is the Borel Poincaré pairing on its target. -/
theorem masterSourcePairing_eq_borel :
    letI := masterTorusAction X I gKir
    letI := masterTorusAction_continuousSMul X I gKir
    letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
    letI : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
    letI : SmoothOfRelativeDimension (masterTargetDimension X I)
        (masterTarget X I).hom := by
          rw [masterTargetDimension_eq X I]
          exact SmoothOfRelativeDimension.of_isIntegral (masterTarget X I).hom
    masterSourcePairing X I r hr hcodim gKir = borelPoincarePairing (masterTargetDimension X I) (masterTarget_borelStage_dimension X I r hr hcodim gKir) := by
  rfl

/-- A master loop monomial is a Laurent-Novikov monomial of a constant Borel class. -/
theorem masterLoopMonomial_eq (β : masterEffectiveMonoid X I) (k : ℤ) :
    letI := masterTorusAction X I gKir
    letI := masterTorusAction_continuousSMul X I gKir
    masterLoopMonomial X I r hr hcodim gKir ω d β k =
      (laurentNovikovMonomial (ComplexPoint (masterTarget X I)) d
        (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω) β k).comp
        (borelBulkConstant (ComplexPoint (masterTarget X I)) d) := by
  apply LinearMap.ext
  intro a
  rfl

/-- A scalar master monomial is the Laurent-Novikov monomial of a constant scalar class. -/
theorem masterScalarMonomial_eq (β : masterEffectiveMonoid X I) (k : ℤ) :
    masterScalarMonomial X I r hr hcodim gKir ω d β k =
      (laurentNovikovMonomial PUnit.{1} d (masterCurveDegree X I r hr hcodim gKir)
        (masterCurveEnergy X I ω) β k).comp (borelBulkConstant PUnit.{1} d) := by
  apply LinearMap.ext
  intro a
  rfl

end HodgeAtoms
