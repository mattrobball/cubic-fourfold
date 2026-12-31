module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_poincare_pairing
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_bilinear_public.BorelShiftsDegree
import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_bulk_pairing

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.EquivariantLoop

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

variable (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] (hY : BorelStageComplexManifolds Y m)


/-- The equivariant Poincaré pairing lowers the total degree by twice the complex dimension. -/
theorem borelPoincarePairing_shiftsDegree :
    BorelShiftsDegree (borelPoincarePairing m hY) (-(2 * m)) := by
  intro k l a b
  have hab : borelPoincarePairing m hY
      (DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) k a)
      (DirectSum.lof ℂ ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) l b) =
      borelPushforwardToPoint m hY (DirectSum.lof ℂ ℕ
        (fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) (k + l)
        (borelCup ℂ Y k l a b)) :=
    congrArg (borelPushforwardToPoint m hY) (DirectSum.of_mul_of
      (A := fun k : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Y k : Type)) a b)
  have h := borelPushforwardToPoint_lof m hY (k + l) (borelCup ℂ Y k l a b)
  rw [← hab] at h
  rcases h with h0 | ⟨n, hn, e, he⟩
  · exact Or.inl h0
  · exact Or.inr ⟨n, by rw [hn]; push_cast; ring, e, he⟩


end HodgeAtoms.EquivariantLoop
