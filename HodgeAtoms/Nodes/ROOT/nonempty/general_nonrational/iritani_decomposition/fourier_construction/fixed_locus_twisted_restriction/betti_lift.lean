module

import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_scalar.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_pull.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract

public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular LaurentPolynomial
open scoped TensorProduct
namespace HodgeAtoms
open QRR
local notation "Laur" => LaurentPolynomial ℂ
set_option backward.isDefEq.respectTransparency false

/-- A class mapping to the fundamental class under coarse evaluation
gives the ordinary trace on all polynomial tests. -/
theorem bigJFixed_betti_lift (F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    (tf : ∀ (t : ℂˣ) (v : ComplexPoint F.over), t • v = v)
    (A : TopCat.{0}) [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    (ta : ∀ (t : ℂˣ) (v : A), t • v = v)
    (r : C(A,ComplexPoint F.over)) (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v) :
    let n := TopologicalSpace.dim F.over.left
    ∀ (z : Homology ℚ A (2*n)), homologyMap ℚ (2*n) (TopCat.ofHom r) z =
        rationalFundamentalClass n F.over →
    ∀ (q : Polynomial (CohomologyRing F)) (k : ℤ),
      (bigJFixed_componentScalar A
        (DirectSum.of (fun i => Laur ⊗[ℚ] (Homology ℚ A i : Type)) (2*n) ((1 : Laur) ⊗ₜ[ℚ] z))
        ((borelTrivialActionPolynomialEquiv A ta).symm
          (borelCohomologyRingPullback (R := ℂ) r hr
            (borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf q)))).coeff k =
        cohomologyForm F (q.toLaurent.coeff k) := by
  intro n z hz q k
  rw [bigJFixed_single_scalar]
  let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf
  let D := borelTrivialActionPolynomialEquiv A ta
  let B := borelCohomologyRingPullback (R := ℂ) r hr
  change mixedKroneckerPairing ℂ A (2*n) (((D.symm (B (E q))).toLaurent.coeff k) (2*n)) z = _
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    have hadd (a b : OrdinaryCohomologyRing A ℂ) : (a + b) (2*n) = a (2*n) + b (2*n) := rfl
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      hadd, LinearMap.add_apply, hp, hq]
  | monomial i y =>
    have hx : D.symm (B (E Polynomial.X)) = Polynomial.X := by
      apply D.symm_apply_eq.mpr
      rw [show E Polynomial.X = _ from (borelTrivialActionPolynomialEquiv_spec _ tf).2,
        show D Polynomial.X = _ from (borelTrivialActionPolynomialEquiv_spec _ ta).2]
      exact borelCohomologyRingPullback_lambda _ hr
    have hy : D.symm (B (E (Polynomial.C y))) =
        Polynomial.C (DirectSum.lmap (fun n =>
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom r) n).hom) y) := by
      apply D.symm_apply_eq.mpr
      rw [show E (Polynomial.C y) = _ from (borelTrivialActionPolynomialEquiv_spec _ tf).1 y,
        show D (Polynomial.C _) = _ from (borelTrivialActionPolynomialEquiv_spec _ ta).1 _]
      exact bigJFixed_ordinary_pull ta tf r hr y
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul E, map_mul B, map_mul D.symm,
      map_pow E, map_pow B, map_pow D.symm, hx, hy, Polynomial.toLaurent_C_mul_X_pow,
      Polynomial.toLaurent_C_mul_X_pow, coeff_C_mul_T, coeff_C_mul_T]
    split
    · rw [DirectSum.lmap_apply]
      exact bigJFixed_fundamental_pairing F (TopCat.ofHom r) z hz y
    · simp

end HodgeAtoms
