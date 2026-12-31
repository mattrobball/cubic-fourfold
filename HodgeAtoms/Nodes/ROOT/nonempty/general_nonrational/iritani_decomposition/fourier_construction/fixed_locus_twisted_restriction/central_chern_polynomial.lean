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

/-- A Chern cap identity for ordinary pairings extends to all polynomial tests. -/
theorem bigJFixed_central_chern_polynomial (X : TopCat.{0}) (c : O(X))
    (x : H(X)) (y : H(X))
    (h : ∀ a, totalMixedKroneckerPairing ℂ X a y = totalMixedKroneckerPairing ℂ X (a * c) x) :
    let ev := fun (M : TopCat.{0}) (v : H(M)) => bigJFixed_componentScalar M
      (DirectSum.lmap (fun i : ℕ => TensorProduct.mk ℚ Laur (Homology ℚ M i : Type) 1) v)
    ∀ A : Polynomial O(X), ev X y A = ev X x (A * Polynomial.C c) := by
  intro ev A
  have ha (M : TopCat.{0}) (v : H(M)) (a b : Polynomial O(M)) :
      ev M v (a + b) = ev M v a + ev M v b := (bigJFixed_component_polynomial M _).1 a b
  induction A using Polynomial.induction_on' with
  | add a b h₁ h₂ => rw [add_mul, ha, ha, h₁, h₂]
  | monomial n a =>
    unfold ev
    rw [Polynomial.monomial_mul_C, bigJFixed_componentMonomial, bigJFixed_componentMonomial, h]

end HodgeAtoms
