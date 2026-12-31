module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Algebra.Order.Group.Int
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.Prod.Lex.Basic

public noncomputable section

open scoped LaurentPolynomial

namespace HodgeAtoms

/-- The coefficients of a twisted genus-zero big J-function in formal coordinates `t_n^{i,k}` of
its input `t(z) = ∑ t_n^{i,k} φ_i λ^k z^n` (`n ≥ 0`, `k ∈ ℤ`). The value at a degree `d`, a
monomial `m` in the coordinates and an integer `p` is the coefficient of `Q^d t^m z^p` in
`z + t(z) + ∑_{i, n, d stable} (Q^d / n!) (φ^i ∪ e) ⟨t(-ψ), …, t(-ψ), φ_i / (z - ψ)⟩_{0,n+1,d}`,
with the coordinates written on the left. Here `corr` gives the twisted descendant correlators, with
values in `ℂ[λ, λ⁻¹]`, `1 / (z - ψ) = ∑_l ψ^l z^{-l-1}`, and `T` is the variable `λ`. The coordinate
`t_n^{i,k}` has the parity of `φ_i`. -/
@[blueprint "twisted_big_j_coefficient"]
def twistedBigJCoefficient {H D I : Type} [Ring H] [Algebra ℂ H] [Zero D]
    [Fintype I] [LinearOrder I]
    (φ : I → H) (deg : I → ℕ) (φdual : I → H) (e : H[T;T⁻¹])
    (corr : ∀ n : ℕ, D → (Fin n → H) → (Fin n → ℕ) → ℂ[T;T⁻¹])
    (d : D) (m : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) (p : ℤ) : H[T;T⁻¹] := by
  classical
  let cls : I ×ₗ (ℕ ×ₗ ℤ) → I := fun a => (ofLex a).1
  let pow : I ×ₗ (ℕ ×ₗ ℤ) → ℕ := fun a => (ofLex (ofLex a).2).1
  let lam : I ×ₗ (ℕ ×ₗ ℤ) → ℤ := fun a => (ofLex (ofLex a).2).2
  let odd : I ×ₗ (ℕ ×ₗ ℤ) → Bool := fun a => decide (Odd (deg (cls a)))
  -- the correlator coefficient of `t^m` with last insertion `φ_i ψ^l`
  let c : I → ℕ → ℂ[T;T⁻¹] := fun i l =>
    descendantBulkCoefficient odd m fun word =>
      let w := word.get
      LaurentPolynomial.C ((-1 : ℂ) ^ (word.map pow).sum) *
        LaurentPolynomial.T (word.map lam).sum *
        corr (word.length + 1) d (Fin.snoc (fun j => φ (cls (w j))) (φ i))
          (Fin.snoc (fun j => pow (w j)) l)
  exact
    (if d = 0 ∧ m = 0 ∧ p = 1 then 1 else 0) +
    (∑ a ∈ m.support, if d = 0 ∧ m = Finsupp.single a 1 ∧ p = (pow a : ℤ) then
      LaurentPolynomial.C (φ (cls a)) * LaurentPolynomial.T (lam a) else 0) +
    (if (d = 0 ∧ m.degree ≤ 1) ∨ 0 ≤ p then 0 else
      ∑ i, (-1 : H[T;T⁻¹]) ^ ((m.toMultiset.countP fun a => odd a = true) * deg i) *
        (LaurentPolynomial.C (φdual i) * e *
          AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom (c i (-p - 1).toNat)))

end HodgeAtoms
