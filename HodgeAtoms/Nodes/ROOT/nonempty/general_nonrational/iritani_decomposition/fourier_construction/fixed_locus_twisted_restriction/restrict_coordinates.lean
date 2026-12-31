module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.big_j_stage_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.stage_zero_api.api
import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public section

open scoped TensorProduct
namespace HodgeAtoms
open QRR TauCeti

/-- Restriction of the ambient basis coordinates commutes with evaluating
the polynomial parameter in a Novikov stage, with the stage scalar on the left. -/
theorem bigJFixed_restrict_coordinates
    {Γ J ν M H : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    [AddCommGroup M] [Module (Polynomial ℂ) M] [Ring H] [Algebra ℂ H]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (n : ℕ)
    (r : M →+ Polynomial H)
    (hr : ∀ (p : Polynomial ℂ) (x : M),
      r (p • x) = p.map (algebraMap ℂ H) * r x) :
    ∃ L : EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H,
      ∀ s x, L (stageBasisCoordinates ω degx pos b n s x) =
        ∑ᶠ l : ℤ, (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
          (Polynomial.toLaurent (r x)).coeff l := by
  classical
  let S := EulerStage ω degx pos n
  let a := laurentToEulerStage ω degx pos n
  let i : S →ₐ[ℂ] S ⊗[ℂ] H := Algebra.TensorProduct.includeLeft
  let e : Polynomial H →ₐ[ℂ] S ⊗[ℂ] H :=
    (Algebra.TensorProduct.map a (AlgHom.id ℂ H)).comp (toLaurentTensor ℂ H)
  have scalar (p : Polynomial ℂ) :
      e (p.map (algebraMap ℂ H)) = i (a (Polynomial.toLaurent p)) := by
    simp [e, i]
  let v (j : ν) : S →ₗ[ℂ] S ⊗[ℂ] H :=
    (LinearMap.mulRight ℂ (e (r (b j)))).comp i.toLinearMap
  let L := TensorProduct.lift (Finsupp.linearCombination ℂ v).flip
  refine ⟨L, fun s x => ?_⟩
  trans i s * e (r x)
  · rw [bigJFixed_stageBasisCoordinates_eq, map_sum]
    have hx : r x = ∑ j, r (b.repr x j • b j) := by
      rw [← map_sum, b.sum_repr]
    rw [hx, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hr, map_mul, scalar, ← mul_assoc, ← map_mul]
    simp [L, Finsupp.linearCombination_single, v, a]
  suffices ∀ p : Polynomial H, i s * e p =
      ∑ᶠ l : ℤ, (s * a (LaurentPolynomial.T l)) ⊗ₜ[ℂ] (Polynomial.toLaurent p).coeff l from
    this (r x)
  have fin (p : Polynomial H) : (Function.support (fun l : ℤ =>
      (s * a (LaurentPolynomial.T l)) ⊗ₜ[ℂ] (Polynomial.toLaurent p).coeff l)).Finite := by
    refine (Polynomial.toLaurent p).coeff.support.finite_toSet.subset ?_
    intro l hl
    exact Finsupp.mem_support_iff.mpr (fun h => hl (by simp only [h, TensorProduct.tmul_zero]))
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, mul_add, hp, hq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, TensorProduct.tmul_add]
    exact (finsum_add_distrib (fin p) (fin q)).symm
  | monomial m h =>
    rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      finsum_eq_single _ (m : ℤ)]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      simp [e, i, Algebra.TensorProduct.tmul_mul_tmul]
    · intro l hl
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hl, TensorProduct.tmul_zero]

end HodgeAtoms
