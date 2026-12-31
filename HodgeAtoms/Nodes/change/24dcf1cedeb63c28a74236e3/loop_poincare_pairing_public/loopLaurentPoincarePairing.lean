module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».novikov_convolution
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.completedBorelBilinear_mem
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_pairing_public.completedBorelPoincarePairing

public noncomputable section

namespace HodgeAtoms.EquivariantLoop

open NativeFilteredGradedModuleCompletion

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] (hY : BorelStageComplexManifolds Y m)
  (d : {a : ℕ // 0 < a} → ℕ)
  {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (energy : M →+ ℝ) (he : ∀ a, 0 ≤ energy a)

/-- The completed coefficient pairing lowers degrees by twice the complex dimension. -/
theorem completedBorelPoincarePairing_mem (u v : ℤ) (x y : borelBulkCompletion Y d)
    (hx : x ∈ coefficientPiece Y d u) (hy : y ∈ coefficientPiece Y d v) :
    completedBorelPoincarePairing m hY d x y ∈
      coefficientPiece PUnit.{1} d (u + v + -(2 * m)) :=
  completedBorelBilinear_mem (borelPoincarePairing m hY) (-(2 * m))
    (borelPoincarePairing_shiftsDegree m hY) d u v x y hx hy


/-- The equivariant Poincaré pairing extended coefficientwise and continuously to the completed
Laurent loop module. -/
@[blueprint "loop_laurent_poincare_pairing"]
def loopLaurentPoincarePairing :
    gradedLaurentNovikovCompletion Y d degM energy →ₗ[ℂ]
      gradedLaurentNovikovCompletion Y d degM energy →ₗ[ℂ]
        gradedLaurentNovikovCompletion PUnit.{1} d degM energy :=
  completedLaurentNovikovConvolution degM energy he
    (completedBorelPoincarePairing m hY d) (-(2 * m))
    (completedBorelPoincarePairing_mem m hY d)

end HodgeAtoms.EquivariantLoop
