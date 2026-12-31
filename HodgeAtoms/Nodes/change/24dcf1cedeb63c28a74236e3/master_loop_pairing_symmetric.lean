module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_pairing_symmetric
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_loop_pairing_public.MasterCohomology.api
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».loop_poincare_pairing_public.loopLaurentPoincarePairing.api
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».master_loop_pairing_public.MasterCohomology
public import HodgeAtoms.Nodes.change.f3571694dd239b4fd8351573_public.masterLoopModule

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

/-- The extended pairing is graded-symmetric for the parity of the total degree. -/
@[blueprint "master_loop_pairing_symmetric"]
theorem masterLoopPoincarePairing_symmetric (u v : ℤ)
    (x y : masterLoopModule X I r hr hcodim gKir ω d)
    (hx : x ∈ masterLoopPiece X I r hr hcodim gKir ω d u)
    (hy : y ∈ masterLoopPiece X I r hr hcodim gKir ω d v) :
    masterLoopPoincarePairing X I r hr hcodim gKir ω d x y =
      (u * v).negOnePow • masterLoopPoincarePairing X I r hr hcodim gKir ω d y x := by
  letI := masterTorusAction X I gKir
  letI := masterTorusAction_continuousSMul X I gKir
  letI : IsIntegral (masterTarget X I).left := (masterBlowupStableMapTarget X I).1
  letI : Smooth (masterTarget X I).hom := (masterBlowupStableMapTarget X I).2.1
  letI : SmoothOfRelativeDimension (masterTargetDimension X I) (masterTarget X I).hom :=
    masterTarget_smooth_dimension X I
  have hStage : BorelStageComplexManifolds (ComplexPoint (masterTarget X I))
      (masterTargetDimension X I) := by
    obtain ⟨m, hs, hStage⟩ := masterTarget_borelStage X I r hr hcodim gKir
    have hm : m = masterTargetDimension X I :=
      (@SmoothOfRelativeDimension.dim_eq _ (masterTarget X I).hom _ _ m hs).symm.trans
        (@SmoothOfRelativeDimension.dim_eq _ (masterTarget X I).hom _ _
          (masterTargetDimension X I) (masterTarget_smooth_dimension X I))
    subst m
    exact hStage
  have hconvolution : ∀ a b f g,
      f ∈ laurentNovikovDegreePiece (ComplexPoint (masterTarget X I)) d
        (masterCurveDegree X I r hr hcodim gKir) a →
      g ∈ laurentNovikovDegreePiece (ComplexPoint (masterTarget X I)) d
        (masterCurveDegree X I r hr hcodim gKir) b →
      laurentNovikovConvolution (completedBorelPoincarePairing (masterTargetDimension X I) hStage d) f g =
        (a * b).negOnePow •
          laurentNovikovConvolution (completedBorelPoincarePairing (masterTargetDimension X I) hStage d) g f := by
    have heven : ∀ a, Even (masterCurveDegree X I r hr hcodim gKir a) :=
      masterCurveDegree_even X I r hr hcodim gKir
    have hpolynomial : ∀ a b p q,
        p ∈ borelBulkDegreePiece (ComplexPoint (masterTarget X I)) d a →
        q ∈ borelBulkDegreePiece (ComplexPoint (masterTarget X I)) d b →
        borelBulkBilinear (borelPoincarePairing (masterTargetDimension X I) hStage) d p q =
          (a * b).negOnePow •
            borelBulkBilinear (borelPoincarePairing (masterTargetDimension X I) hStage) d q p := by
      intro a b p q hp hq
      exact borelBulkPoincarePairing_symmetric (masterTargetDimension X I) hStage d a b p q hp hq
    have hcoeff : ∀ a b p q,
        p ∈ coefficientPiece (ComplexPoint (masterTarget X I)) d a →
        q ∈ coefficientPiece (ComplexPoint (masterTarget X I)) d b →
        completedBorelPoincarePairing (masterTargetDimension X I) hStage d p q =
          (a * b).negOnePow •
            completedBorelPoincarePairing (masterTargetDimension X I) hStage d q p := by
      intro a b p q hp hq
      exact completedBorelPoincarePairing_symmetric_of_polynomial
        (masterTargetDimension X I) hStage d hpolynomial a b p q hp hq
    intro a b f g hf hg
    exact laurentNovikovConvolution_symmetric (masterTargetDimension X I) hStage d
      (masterCurveDegree X I r hr hcodim gKir) heven hcoeff a b f g hf hg
  rw [masterLoopPiece_eq_completion] at hx hy
  rw [masterLoopPoincarePairing_eq_loop X I r hr hcodim gKir ω d hStage]
  exact loopLaurentPoincarePairing_symmetric_of_convolution (masterTargetDimension X I) hStage d
    (masterCurveDegree X I r hr hcodim gKir) (masterCurveEnergy X I ω)
    (masterCurveEnergy_nonneg X I ω) hconvolution u v x y hx hy

end HodgeAtoms
