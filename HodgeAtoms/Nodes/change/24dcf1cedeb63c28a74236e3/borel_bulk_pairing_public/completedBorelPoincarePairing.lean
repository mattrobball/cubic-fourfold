module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.completedBorelBilinear
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».bilinear_completion_symmetric
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_pairing_public.borelPoincarePairing_shiftsDegree

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.EquivariantLoop

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

variable (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] (hY : BorelStageComplexManifolds Y m)



/-- The equivariant Poincaré pairing extended continuously to the completed coefficients
`H_T^*(Y; ℂ)[[b]]` with the Koszul rule `⟨α ⊗ p, β ⊗ q⟩ = (-1)^{|p||β|} ⟨α, β⟩ ⊗ p q`, with values
in `H_T^*(pt; ℂ)[[b]]`. -/
@[blueprint "completed_borel_poincare_pairing"]
def completedBorelPoincarePairing (d : {a : ℕ // 0 < a} → ℕ) :
    borelBulkCompletion Y d →ₗ[ℂ] borelBulkCompletion Y d →ₗ[ℂ]
      borelBulkCompletion PUnit.{1} d :=
  completedBorelBilinear (borelPoincarePairing m hY) (-(2 * m)) (borelPoincarePairing_shiftsDegree m hY) d

/-- Polynomial graded symmetry extends to the completed Borel pairing. -/
theorem completedBorelPoincarePairing_symmetric_of_polynomial
    (d : {a : ℕ // 0 < a} → ℕ)
    (hs : ∀ u v x y, x ∈ borelBulkDegreePiece Y d u → y ∈ borelBulkDegreePiece Y d v →
      borelBulkBilinear (borelPoincarePairing m hY) d x y =
        (u * v).negOnePow • borelBulkBilinear (borelPoincarePairing m hY) d y x)
    (u v : ℤ) (x y : borelBulkCompletion Y d)
    (hx : x ∈ NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y d)
      (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d) u)
    (hy : y ∈ NativeFilteredGradedModuleCompletion.piece (borelBulkDegreePiece Y d)
      (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d) v) :
    completedBorelPoincarePairing m hY d x y =
      (u * v).negOnePow • completedBorelPoincarePairing m hY d y x := by
  exact NativeFilteredGradedModuleCompletion.bilinearMap_symmetric
    (borelBulkDegreePiece Y d) (borelBulkFiltration Y d) (borelBulkFiltration_antitone Y d)
    (borelBulkDegreePiece PUnit.{1} d) (borelBulkFiltration PUnit.{1} d)
    (borelBulkFiltration_antitone PUnit.{1} d) (borelBulkBilinear (borelPoincarePairing m hY) d)
    (-(2 * m)) (borelBulkBilinear_mem (borelPoincarePairing m hY) (-(2 * m))
      (borelPoincarePairing_shiftsDegree m hY) d)
    (borelBulkBilinear_filtration_left (borelPoincarePairing m hY) d)
    (borelBulkBilinear_filtration_right (borelPoincarePairing m hY) d)
    (fun u v => (u * v).negOnePow) hs u v x y hx hy

end HodgeAtoms.EquivariantLoop
