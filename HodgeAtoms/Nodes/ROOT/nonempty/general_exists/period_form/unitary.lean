module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.UnitaryGroup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.unitary.dual_vector
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

open MvPolynomial Matrix

namespace HodgeAtoms

/-- Applying a matrix to all arguments multiplies the determinant form by the determinant of the
matrix. -/
theorem complexDetForm_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → Fin n → ℂ) :
    complexDetForm n (fun i => A *ᵥ v i) = A.det * complexDetForm n v := by
  rw [complexDetForm_apply, complexDetForm_apply, ← det_transpose A, mul_comm, ← det_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]

/-- **Unitary symmetry of the period lift.** For a unitary matrix `A`, the period lift of `F` at
`A x` on the vectors `A v j` is `det A` times the period lift of `F ∘ A` at `x` on the `v j`. -/
@[blueprint "nl_period_lift_unitary"]
theorem periodLift_unitary {k d : ℕ} {A : Matrix (Fin (k + 1 + 2)) (Fin (k + 1 + 2)) ℂ}
    (hA : A ∈ unitaryGroup (Fin (k + 1 + 2)) ℂ) {F : MvPolynomial (Fin (k + 1 + 2)) ℂ}
    (hF : F.IsHomogeneous (d + 1)) (x : Fin (k + 1 + 2) → ℂ)
    (hx : ∃ i, eval (A *ᵥ x) (pderiv i F) ≠ 0) (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) :
    periodLift F (A *ᵥ x) (fun j => A *ᵥ v j) =
      A.det * periodLift (aeval (fun i => ∑ j, C (A i j) * X j) F) x v := by
  have hFA : (aeval (fun i => ∑ j, C (A i j) * X j) F :
      MvPolynomial (Fin (k + 1 + 2)) ℂ).IsHomogeneous (d + 1) := by
    have h := hF.aeval (fun i => ∑ j, C (A i j) * X j) (n := 1) fun i =>
      IsHomogeneous.sum _ _ _ fun j _ => by
        simpa using (isHomogeneous_C (Fin (k + 1 + 2)) (A i j)).mul (isHomogeneous_X ℂ j)
    simpa using h
  have hcons {m : ℕ} (a : Fin (k + 1 + 2) → ℂ) (w : Fin m → Fin (k + 1 + 2) → ℂ) :
      vecCons (A *ᵥ a) (fun i => A *ᵥ w i) = fun i => A *ᵥ vecCons a w i := by
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
  rw [periodLift_apply hF _ hx, periodLift_apply hFA x (exists_pderiv_ne_linearChange hA hx),
    mul_add, Finset.mul_sum]
  congr 1
  · rw [← complexDetForm_mulVec, ← hcons, ← hcons]
    congr 2
    rw [dualVector_unitary hA, ← mulVec_smul, fderiv_dualVector_unitary hA x hx,
      fderiv_dualVector_unitary hA x hx, ← mulVec_smul, ← mulVec_sub, ← mulVec_smul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← complexDetForm_mulVec, ← hcons, ← hcons, ← hcons,
      dualVector_unitary hA, fderiv_dualVector_unitary hA x hx]
    rfl

end HodgeAtoms
