module

public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import Mathlib.Data.Finsupp.Multiset
import all HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient

public section

open scoped LaurentPolynomial

namespace HodgeAtoms

open Classical in
/-- Unfolding equation for `twistedBigJCoefficient`, with the local abbreviations of its
definition expanded. -/
theorem twistedBigJCoefficient_eq {H D I : Type} [Ring H] [Algebra ℂ H] [Zero D]
    [Fintype I] [LinearOrder I]
    (φ : I → H) (deg : I → ℕ) (φdual : I → H) (e : H[T;T⁻¹])
    (corr : ∀ n : ℕ, D → (Fin n → H) → (Fin n → ℕ) → ℂ[T;T⁻¹])
    (d : D) (m : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) (p : ℤ) :
    twistedBigJCoefficient φ deg φdual e corr d m p =
      let cls : I ×ₗ (ℕ ×ₗ ℤ) → I := fun a => (ofLex a).1
      let pow : I ×ₗ (ℕ ×ₗ ℤ) → ℕ := fun a => (ofLex (ofLex a).2).1
      let lam : I ×ₗ (ℕ ×ₗ ℤ) → ℤ := fun a => (ofLex (ofLex a).2).2
      let odd : I ×ₗ (ℕ ×ₗ ℤ) → Bool := fun a => decide (Odd (deg (cls a)))
      let c : I → ℕ → ℂ[T;T⁻¹] := fun i l =>
        descendantBulkCoefficient odd m fun word =>
          let w := word.get
          LaurentPolynomial.C ((-1 : ℂ) ^ (word.map pow).sum) *
            LaurentPolynomial.T (word.map lam).sum *
            corr (word.length + 1) d (Fin.snoc (fun j => φ (cls (w j))) (φ i))
              (Fin.snoc (fun j => pow (w j)) l)
      (if d = 0 ∧ m = 0 ∧ p = 1 then 1 else 0) +
      (∑ a ∈ m.support, if d = 0 ∧ m = Finsupp.single a 1 ∧ p = (pow a : ℤ) then
        LaurentPolynomial.C (φ (cls a)) * LaurentPolynomial.T (lam a) else 0) +
      (if (d = 0 ∧ m.degree ≤ 1) ∨ 0 ≤ p then 0 else
        ∑ i, (-1 : H[T;T⁻¹]) ^ ((m.toMultiset.countP fun a => odd a = true) * deg i) *
          (LaurentPolynomial.C (φdual i) * e *
            AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom (c i (-p - 1).toNat))) := by
  classical
  unfold twistedBigJCoefficient
  rfl

end HodgeAtoms
