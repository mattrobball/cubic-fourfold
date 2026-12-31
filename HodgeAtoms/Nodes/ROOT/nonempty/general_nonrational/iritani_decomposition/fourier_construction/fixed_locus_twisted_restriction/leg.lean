module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Complex.Basic

public section
namespace HodgeAtoms
open scoped Classical

/-- Contribution of one leg in a labelled graph, with its marks already ordered. -/
noncomputable def bigJFixed_leg {Γ ν : Type} [AddCommMonoid Γ] {N : ℕ}
    (δ : Fin N → ℕ) (src dual : Fin N → ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (m : ℕ) (d : Γ) (k : Fin m → ℕ) (t : ℕ) (w : Fin m → Fin N) (r : ν) : LaurentPolynomial ℂ :=
  if h : m = 1 ∧ d = 0 then
    let a : Fin m := ⟨0,by rw [h.1]; decide⟩
    if t = k a then src (w a) r else 0
  else if m = 0 ∧ d = 0 then 0
  else
    (-1 : LaurentPolynomial ℂ) ^ (t + 1) *
      ∑ l, (-1 : LaurentPolynomial ℂ) ^ (δ l) *
        D m d (Fin.snoc (α := fun _ => Fin N) w l) k t * dual l r

end HodgeAtoms
