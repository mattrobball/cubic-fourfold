module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.big_j_stage_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.stage_zero_api.api
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct

public section

open scoped TensorProduct
namespace HodgeAtoms
open QRR TauCeti

variable {Γ J ν M H I : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    [AddCommGroup M] [Module (Polynomial ℂ) M] [Ring H] [Algebra ℂ H]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (n : ℕ)
    (r : M → Polynomial H)
    (L : EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H)
    (hr : ∀ s x, L (stageBasisCoordinates ω degx pos b n s x) =
        ∑ᶠ l : ℤ, (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
          (Polynomial.toLaurent (r x)).coeff l)
    (φ : Module.Basis I ℂ H)

include hr in
/-- Take one coordinate of the prescribed polynomial restriction at an Euler stage. -/
theorem bigJFixed_restrict_repr (s : EulerStage ω degx pos n) (x : M) (i : I) :
    (φ.baseChange (EulerStage ω degx pos n)).repr (L (stageBasisCoordinates ω degx pos b n s x)) i =
    s * laurentToEulerStage ω degx pos n (TensorProduct.rid ℂ (LaurentPolynomial ℂ)
      ((φ.coord i).lTensor (LaurentPolynomial ℂ) (toLaurentTensor ℂ H (r x)))) := by
  classical
  rw [hr]
  let a := laurentToEulerStage ω degx pos n
  have fin (p : Polynomial H) : (Function.support (fun l : ℤ =>
      (s * a (LaurentPolynomial.T l)) ⊗ₜ[ℂ] (Polynomial.toLaurent p).coeff l)).Finite := by
    refine (Polynomial.toLaurent p).coeff.support.finite_toSet.subset ?_
    intro l hl
    exact Finsupp.mem_support_iff.mpr (fun h => hl (by simp only [h, TensorProduct.tmul_zero]))
  generalize r x = p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, TensorProduct.tmul_add,
      mul_add]
    unfold a at fin
    rw [finsum_add_distrib (fin p) (fin q), map_add, Finsupp.add_apply, hp, hq]
  | monomial m h =>
    rw [Polynomial.toLaurent_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T,
      finsum_eq_single _ (m : ℤ)]
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, Module.Basis.baseChange_repr_tmul]
      simp [Module.Basis.coord_apply]
    · intro l hl
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hl, TensorProduct.tmul_zero]

include hr in
/-- A free mark restricts by summing its ambient basis coefficients against the restricted basis. -/
theorem bigJFixed_free_repr (z : EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ)) (j : I) :
    (φ.baseChange (EulerStage ω degx pos n)).repr (L z) j =
    ∑ i, (Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).repr z i *
      laurentToEulerStage ω degx pos n (TensorProduct.rid ℂ (LaurentPolynomial ℂ)
        ((φ.coord j).lTensor (LaurentPolynomial ℂ) (toLaurentTensor ℂ H (r (b i))))) := by
  classical
  have hexp : ∀ i : ν, stageBasisCoordinates ω degx pos b n
        (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
          (z) i) (b i) =
      (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
          (z) i) ⊗ₜ[ℂ]
        Finsupp.single i 1 := by
    intro i
    rw [bigJFixed_stageBasisCoordinates_eq]
    refine (Finset.sum_eq_single i ?_ ?_).trans ?_
    · intro j _ hji
      have hrepr : b.repr (b i) j = 0 := by
        rw [Module.Basis.repr_self]
        exact Finsupp.single_eq_of_ne hji
      rw [hrepr]
      simp
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
    · have hrepr : b.repr (b i) i = 1 := by simp
      rw [hrepr]
      simp
  have hsum : (∑ i, stageBasisCoordinates ω degx pos b n
        (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
          (z) i) (b i)) =
      z := by
    calc (∑ i, stageBasisCoordinates ω degx pos b n
          (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
            (z) i) (b i))
        = ∑ i, (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
            (z) i) ⊗ₜ[ℂ]
            Finsupp.single i 1 :=
        Finset.sum_congr rfl fun i _ => hexp i
      _ = ∑ i, (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
            (z) i) •
            ((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)) i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, Finsupp.coe_basisSingleOne]
      _ = z :=
        (Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).sum_repr _
  conv_lhs => rw [← hsum, map_sum, map_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => bigJFixed_restrict_repr ω degx pos b n r L hr φ _ _ _

end HodgeAtoms
