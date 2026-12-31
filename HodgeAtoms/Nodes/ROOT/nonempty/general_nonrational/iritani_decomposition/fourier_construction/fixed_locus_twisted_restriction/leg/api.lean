module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.leg
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.leg

public section
namespace HodgeAtoms
open scoped Classical

/-- Evaluate the leg according to its degree and number of marks. -/
theorem bigJFixed_leg_def {Γ ν : Type} [AddCommMonoid Γ] {N : ℕ}
    (δ : Fin N → ℕ) (src dual : Fin N → ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (m : ℕ) (d : Γ) (k : Fin m → ℕ) (t : ℕ) (w : Fin m → Fin N) (r : ν) :
    bigJFixed_leg δ src dual D m d k t w r =
  if h : m = 1 ∧ d = 0 then
    let a : Fin m := ⟨0,by rw [h.1]; decide⟩
    if t = k a then src (w a) r else 0
  else if m = 0 ∧ d = 0 then 0
  else
    (-1 : LaurentPolynomial ℂ) ^ (t + 1) *
      ∑ l, (-1 : LaurentPolynomial ℂ) ^ (δ l) *
        D m d (Fin.snoc (α := fun _ => Fin N) w l) k t * dual l r := by
  rfl

end HodgeAtoms
