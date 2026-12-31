module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_monomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_polynomial.api

public noncomputable section
open AlgebraicTopology.Singular CategoryTheory
open scoped TensorProduct DirectSum
namespace HodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ
local notation "O(" X ")" => OrdinaryCohomologyRing X ℂ
set_option quotPrecheck false
local notation "H(" X ")" => ⨁ i : ℕ, ↥(Homology ℚ X i)

/-- Extend an ordinary contraction of homology classes to two polynomial tests
by multiplying the Laurent powers and preserving the order of both insertions. -/
theorem bigJFixed_diagonalPolynomial (L R W : TopCat.{0})
    (l : O(L) →+* O(W)) (r : O(R) →+* O(W))
    (x : H(L)) (y : H(R)) (z : H(W)) {I : Type} [Fintype I] (deg : I → ℕ)
    (f : I → O(L)) (g : I → O(R))
    (h : ∀ a b, totalMixedKroneckerPairing ℂ W (l a * r b) z =
      ∑ e, (-1 : ℤ)^deg e • (totalMixedKroneckerPairing ℂ L (a * f e) x *
        totalMixedKroneckerPairing ℂ R (g e * b) y)) :
    let ev := fun (M : TopCat.{0}) (v : H(M)) => bigJFixed_componentScalar M
      (DirectSum.lmap (fun i : ℕ => TensorProduct.mk ℚ Laur (Homology ℚ M i : Type) 1) v)
    ∀ A : Polynomial O(L), ∀ B : Polynomial O(R),
      ev W z (A.map l * B.map r) =
      ∑ e, (-1 : ℤ)^deg e • (ev L x (A * Polynomial.C (f e)) * ev R y (Polynomial.C (g e) * B)) := by
  intro ev
  have ha (M : TopCat.{0}) (v : H(M)) (a b : Polynomial O(M)) :
      ev M v (a + b) = ev M v a + ev M v b := (bigJFixed_component_polynomial M _).1 a b
  have hm (M : TopCat.{0}) (v : H(M)) (n : ℕ) (a : O(M)) :
      ev M v (Polynomial.monomial n a) =
        LaurentPolynomial.C (totalMixedKroneckerPairing ℂ M a v) * LaurentPolynomial.T (n : ℤ) :=
    bigJFixed_componentMonomial M v n a
  intro A
  induction A using Polynomial.induction_on' with
  | add a b h₁ h₂ =>
    intro B
    simp only [Polynomial.map_add, add_mul, ha, h₁, h₂, smul_add, Finset.sum_add_distrib]
  | monomial n a =>
    intro B
    induction B using Polynomial.induction_on' with
    | add b c h₁ h₂ =>
      simp only [Polynomial.map_add, mul_add, ha, h₁, h₂, smul_add, Finset.sum_add_distrib]
    | monomial m b =>
      simp only [Polynomial.map_monomial, ← Polynomial.monomial_zero_left,
        Polynomial.monomial_mul_monomial, add_zero, zero_add, hm, h,
        map_sum, Finset.sum_mul, map_zsmul, smul_mul_assoc, map_mul, Nat.cast_add, LaurentPolynomial.T_add]
      refine Finset.sum_congr rfl fun e _ => ?_
      congr 1
      ring

end HodgeAtoms
