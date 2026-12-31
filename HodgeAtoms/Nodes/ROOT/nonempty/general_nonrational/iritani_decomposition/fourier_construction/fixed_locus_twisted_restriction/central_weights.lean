module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_series
import TauCeti.RingTheory.PowerSeries.Log.Basic
public section
open PowerSeries
namespace HodgeAtoms
universe u

/-- Transfer the exponential product from the index character algebra to the
Chern algebra of the resolutions and clear every denominator there. -/
theorem bigJFixed_central_weights {A B : Type u} {I : Type*} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] [Fintype I] (f : A →ₐ[ℚ] B)
    {r s : I → ℕ} (a : ∀ i, Fin (r i) → B) (b : ∀ i, Fin (s i) → B)
    (q : I → ℚ) (p : I → PowerSeries A) (hz : ∀ i, constantCoeff (p i) = 0)
    (hp : ∀ i k, f (coeff k (p i)) = if k = 0 then 0 else
      ((-1 : ℚ) ^ k * ((k - 1).factorial : ℚ) * q i ^ k) •
      (MvPolynomial.aeval (a i) (TauCeti.chernCharacterPolynomial (r i) k) -
       MvPolynomial.aeval (b i) (TauCeti.chernCharacterPolynomial (s i) k))) :
    PowerSeries.map f.toRingHom (∏ i, (exp ℚ).subst (p i)) *
      (∏ i, rescale (algebraMap ℚ B (q i)) (TauCeti.chernSeries (a i))) =
       ∏ i, rescale (algebraMap ℚ B (q i)) (TauCeti.chernSeries (b i)) := by
  have rat {R : Type u} [CommRing R] [Algebra ℚ R] (x : PowerSeries R) (hx : HasSubst x) :
      (exp ℚ).subst x = (exp R).subst x := by
    apply PowerSeries.ext
    intro k
    rw [coeff_subst' hx, coeff_subst' hx]
    apply finsum_congr
    intro d
    rw [coeff_exp, coeff_exp, Algebra.smul_def, Algebra.smul_def]
    congr 1
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hx := HasSubst.of_constantCoeff_zero' (hz i)
  have hy : HasSubst (PowerSeries.map f.toRingHom (p i)) :=
    HasSubst.of_constantCoeff_zero' (by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
        hz, map_zero])
  rw [rat _ hx, map_subst_exp _ hx, ← rat _ hy]
  exact bigJFixed_central_series (a i) (b i) (q i) _ fun k => by
    rw [coeff_map]
    exact hp i k
end HodgeAtoms
