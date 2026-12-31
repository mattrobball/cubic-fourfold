module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.unitary
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases

public section

open Matrix

namespace HodgeAtoms

/-- The vector `(y₀, -y₀, y₁, -y₁, y₂, -y₂)`. -/
local notation "emb(" y ")" => (![y 0, -y 0, y 1, -y 1, y 2, -y 2] : Fin 6 → ℂ)

/-- The vector `(y₀, y₀, y₁, y₁, y₂, y₂)`. -/
local notation "sym(" y ")" => (![y 0, y 0, y 1, y 1, y 2, y 2] : Fin 6 → ℂ)

/-- The determinant form in six variables is zero as soon as four of its arguments are of the form
`(y₀, -y₀, y₁, -y₁, y₂, -y₂)`. -/
theorem complexDetForm_eq_zero_of_four {v : Fin 6 → Fin 6 → ℂ} {s : Fin 4 → Fin 6}
    (hs : Function.Injective s) {q : Fin 4 → Fin 3 → ℂ} (h : ∀ i, v (s i) = emb((q i))) :
    complexDetForm 6 v = 0 := by
  by_contra hne
  have hv : LinearIndependent ℂ v := by
    by_contra hd
    refine hne ((complexDetForm_apply 6 v).trans ?_)
    exact det_eq_zero_of_not_linearIndependent_rows (A := Matrix.of v) hd
  let e : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) :=
    { toFun := fun y => emb(y)
      map_add' := fun a b => by
        funext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c a => by
        funext i
        fin_cases i <;> simp }
  have h1 : LinearIndependent ℂ (e ∘ q) := by
    have : e ∘ q = v ∘ s := funext fun i => (h i).symm
    rw [this]
    exact hv.comp s hs
  have h2 := (LinearIndependent.of_comp e h1).fintype_card_le_finrank
  simp at h2

/-- The determinant of three vectors of the form `(p₀, p₀, p₁, p₁, p₂, p₂)` and three of the form
`(q₀, -q₀, q₁, -q₁, q₂, -q₂)`. -/
@[blueprint "nl_plane_determinant"]
theorem complexDetForm_sym_emb (p₁ p₂ p₃ q₁ q₂ q₃ : Fin 3 → ℂ) :
    complexDetForm 6 ![sym(p₁), sym(p₂), emb(q₁), sym(p₃), emb(q₂), emb(q₃)] =
      -8 * (complexDetForm 3 ![p₁, p₂, p₃] * complexDetForm 3 ![q₁, q₂, q₃]) := by
  let A : Matrix (Fin 6) (Fin 6) ℂ := !![1, 0, 0, 1, 0, 0; 1, 0, 0, -1, 0, 0; 0, 1, 0, 0, 1, 0;
    0, 1, 0, 0, -1, 0; 0, 0, 1, 0, 0, 1; 0, 0, 1, 0, 0, -1]
  have h : ![sym(p₁), sym(p₂), emb(q₁), sym(p₃), emb(q₂), emb(q₃)] =
      fun i => A *ᵥ (![![p₁ 0, p₁ 1, p₁ 2, 0, 0, 0], ![p₂ 0, p₂ 1, p₂ 2, 0, 0, 0],
        ![0, 0, 0, q₁ 0, q₁ 1, q₁ 2], ![p₃ 0, p₃ 1, p₃ 2, 0, 0, 0],
        ![0, 0, 0, q₂ 0, q₂ 1, q₂ 2], ![0, 0, 0, q₃ 0, q₃ 1, q₃ 2]] : Fin 6 → Fin 6 → ℂ) i := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [A, mulVec, dotProduct, Fin.sum_univ_succ]
  have hA : A.det = 8 := by
    simp [A, det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  rw [h, complexDetForm_mulVec, hA, complexDetForm_apply, complexDetForm_apply,
    complexDetForm_apply, det_fin_three, det_fin_three]
  simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  ring

/-- The determinant form in three variables, written out. -/
theorem complexDetForm_three (a b c : Fin 3 → ℂ) :
    complexDetForm 3 ![a, b, c] = a 0 * b 1 * c 2 - a 0 * b 2 * c 1 - a 1 * b 0 * c 2 +
      a 1 * b 2 * c 0 + a 2 * b 0 * c 1 - a 2 * b 1 * c 0 := by
  rw [complexDetForm_apply, det_fin_three]
  simp

end HodgeAtoms
