module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support

public section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular LaurentPolynomial
open scoped TensorProduct Classical
namespace HodgeAtoms
local notation "Laur" => LaurentPolynomial ℂ

/-- A lifted ordinary homology class tests just the matching degree of
each Laurent coefficient. -/
theorem bigJFixed_single_scalar (M : TopCat.{0}) (v : ℕ) (z : Homology ℚ M v)
    (p : Polynomial (OrdinaryCohomologyRing M ℂ)) (k : ℤ) :
    (bigJFixed_componentScalar M
      (DirectSum.of (fun i => Laur ⊗[ℚ] (Homology ℚ M i : Type)) v ((1 : Laur) ⊗ₜ[ℚ] z))
      p).coeff k =
      mixedKroneckerPairing ℂ M v ((p.toLaurent.coeff k) v) z := by
  unfold bigJFixed_componentScalar
  rw [Finset.sum_eq_single v]
  · simp only [DirectSum.of_eq_same, TensorProduct.lift.tmul]
    let J : OrdinaryCohomologyRing M ℂ →ₗ[ℂ] ℂ :=
      { toFun := fun a => mixedKroneckerPairing ℂ M v (a v) z
        map_add' := fun a b => by simp
        map_smul' := fun c a => by
          change mixedKroneckerPairing ℂ M v (c • a v) z = _
          rw [map_smul]
          rfl }
    have term (i : ℕ) :
        let h := ((algebraMap ℂ Laur).toAddMonoidHom.toRatLinearMap).comp
          (mixedKroneckerPairing ℂ M v ((p.coeff i) v))
        ((LinearMap.mul ℚ Laur).compl₂ h) 1 z = C (J (p.coeff i)) := by
      change (1 : Laur) * C (J (p.coeff i)) = _
      rw [one_mul]
    change (∑ i ∈ p.support, T (i : ℤ) * _).coeff k = J (p.toLaurent.coeff k)
    conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow p, map_sum]
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [term, T_mul, Polynomial.toLaurent_C_mul_X_pow, coeff_C_mul_T, coeff_C_mul_T]
    split <;> simp
  · intro i _ hne
    simp only [DirectSum.of_eq_of_ne v i _ hne, map_zero, mul_zero, Finset.sum_const_zero]
  · intro hn
    have hz := DFinsupp.notMem_support_iff.mp hn
    simp only [hz, map_zero, mul_zero, Finset.sum_const_zero]

end HodgeAtoms
