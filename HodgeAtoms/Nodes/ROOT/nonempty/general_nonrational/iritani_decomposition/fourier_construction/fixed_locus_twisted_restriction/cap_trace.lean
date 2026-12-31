module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_three
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_contract
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms
open QRR LaurentPolynomial
local notation "Laur" => LaurentPolynomial ℂ
local notation "Λ" => Polynomial ℂ

/-- Clearing the negative powers of the inverse Euler class reduces the
twisted trace to ordinary integration after capping with the Euler class. -/
theorem bigJFixed_cap_trace (F : SmoothProjectiveComplexVariety) {W : Finset ℤ}
    (hw : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    (tf : ∀ (t : ℂˣ) (v : ComplexPoint F.over), t • v = v)
    (A : TopCat.{0}) [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    (ta : ∀ (t : ℂˣ) (v : A), t • v = v)
    (r : C(A,ComplexPoint F.over)) (hr : ∀ (t : ℂˣ) (v : A), r (t • v) = t • r v)
    (z : DirectSum ℕ (fun v => Laur ⊗[ℚ] (Homology ℚ A v : Type))) :
    let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) tf
    let L := fun p => bigJFixed_componentScalar A z ((borelTrivialActionPolynomialEquiv A ta).symm
      (borelCohomologyRingPullback (R := ℂ) r hr (E p)))
    ∀ e : Polynomial (CohomologyRing F),
      e.toLaurent = gradedBundleEquivariantEulerClass F W V →
      (∀ (q : Polynomial (CohomologyRing F)) (k : ℤ),
        (L (q * e)).coeff k = cohomologyForm F (q.toLaurent.coeff k)) →
      ∀ y : CohomologyRing F, L (Polynomial.C y) =
        eulerNormalizationTwistedCorrelator F hw V 3 0 ![y,1,1] 0 := by
  intro E L e he hcap y
  obtain ⟨inv,hi,ht⟩ := bigJFixed_inverse_trace F hw V
  obtain ⟨n,q,hq⟩ := exists_T_pow (C y * inv)
  have hprod : q * e = Polynomial.C y * Polynomial.X ^ n := by
    apply Polynomial.toLaurent_injective
    rw [map_mul, hq, he, Polynomial.toLaurent_C_mul_X_pow, mul_assoc, mul_assoc (C y),
      T_mul, ← mul_assoc inv, hi, one_mul]
  let B := BorelCohomologyRing (ComplexPoint F.over) ℂ
  let : Module Λ B := Module.compHom B
    (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint F.over) ℂ)).toRingHom
  obtain ⟨P,hs,hP⟩ := bigJFixed_component_pull A ta r hr z
  have hL (p) : L p = P (E p) := (hP _).symm
  have hmul : E (Polynomial.C y * Polynomial.X ^ n) =
      (Polynomial.X ^ n : Λ) • E (Polynomial.C y) := by
    change _ = Polynomial.aeval (borelLambda (ComplexPoint F.over) ℂ) (Polynomial.X ^ n : Λ) * _
    rw [← Polynomial.X_pow_mul_C, map_mul, map_pow, map_pow, Polynomial.aeval_X,
      show E Polynomial.X = _ from (borelTrivialActionPolynomialEquiv_spec _ tf).2]
  apply LaurentPolynomial.ext
  intro k
  have h := hcap q (k+n)
  rw [hprod, hL, hmul, hs, Polynomial.toLaurent_X_pow, T_mul, coeff_mul_T, hq,
    coeff_mul_T, add_sub_cancel_right, coeff_C_mul] at h
  rw [hL, h]
  simpa using (ht ![y,1,1] k).symm

end HodgeAtoms
