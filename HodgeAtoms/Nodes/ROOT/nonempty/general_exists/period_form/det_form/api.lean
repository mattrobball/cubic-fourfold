module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form
import all HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form

public section

namespace HodgeAtoms

/-- The value of the determinant form is the determinant of the matrix with the given rows. -/
theorem complexDetForm_apply (n : ℕ) (v : Fin n → Fin n → ℂ) :
    complexDetForm n v = (Matrix.of v).det := by
  rfl

/-- The determinant form is complex linear in every argument. -/
theorem complexDetForm_update_smul (n : ℕ) (v : Fin n → Fin n → ℂ) (i : Fin n) (c : ℂ)
    (a : Fin n → ℂ) :
    complexDetForm n (Function.update v i (c • a)) =
      c * complexDetForm n (Function.update v i a) :=
  (Matrix.detRowAlternating : (Fin n → ℂ) [⋀^Fin n]→ₗ[ℂ] ℂ).map_update_smul v i c a

/-- The determinant form is complex linear in its first argument. -/
theorem complexDetForm_vecCons_smul {n : ℕ} (c : ℂ) (a : Fin (n + 1) → ℂ)
    (w : Fin n → Fin (n + 1) → ℂ) :
    complexDetForm (n + 1) (Matrix.vecCons (c • a) w) =
      c * complexDetForm (n + 1) (Matrix.vecCons a w) := by
  have h (b : Fin (n + 1) → ℂ) :
      Matrix.vecCons b w = Function.update (Matrix.vecCons a w) 0 b := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [h (c • a), h a, complexDetForm_update_smul]
  simp

/-- The determinant form is complex linear in its second argument. -/
theorem complexDetForm_vecCons_vecCons_smul {n : ℕ} (c : ℂ) (a b : Fin (n + 2) → ℂ)
    (w : Fin n → Fin (n + 2) → ℂ) :
    complexDetForm (n + 2) (Matrix.vecCons a (Matrix.vecCons (c • b) w)) =
      c * complexDetForm (n + 2) (Matrix.vecCons a (Matrix.vecCons b w)) := by
  have h (e : Fin (n + 2) → ℂ) : Matrix.vecCons a (Matrix.vecCons e w) =
      Function.update (Matrix.vecCons a (Matrix.vecCons b w)) 1 e := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · refine Fin.cases ?_ (fun l => ?_) j
      · simp
      · rw [Function.update_of_ne (by simp [Fin.ext_iff])]
        rfl
  rw [h (c • b), h b, complexDetForm_update_smul]
  simp

end HodgeAtoms
