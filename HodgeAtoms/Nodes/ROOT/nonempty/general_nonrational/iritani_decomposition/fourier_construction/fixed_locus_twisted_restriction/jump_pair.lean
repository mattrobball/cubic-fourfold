module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_expansion_at_zero
import Mathlib.Algebra.BigOperators.Finprod

public section
namespace HodgeAtoms
open QRR
open scoped TensorProduct

/-- For one Novikov and bulk monomial, a common recurrence on every diagonal
of the difference of two expansions passes to the lambda-normalized stage. -/
theorem bigJFixed_jump_pair
    {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J] [AddCommGroup H] [Module ℂ H]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (n : ℕ)
    (x : EulerStage ω degx pos n)
    (u v : ℤ → ℤ → H) (hu : ∀ k, (Function.support (u k)).Finite)
    (hv : ∀ k, (Function.support (v k)).Finite)
    (s : Finset ℕ) (c : ℕ → ℂ)
    (h : ∀ r k : ℤ, u k (r - k) - v k (r - k) =
      ∑ j ∈ s, c j • (u (k - (j + 1 : ℤ)) (r - (k - (j + 1 : ℤ))) -
        v (k - (j + 1 : ℤ)) (r - (k - (j + 1 : ℤ))))) :
    let entry (w : ℤ → ℤ → H) (k : ℤ) :=
      ∑ᶠ a, (x * laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ] w k a
    let g (k : ℤ) := (LinearMap.mulRight ℂ
      (laurentToEulerStage ω degx pos n (LaurentPolynomial.T k))).rTensor H
        (entry u k - entry v k)
    ∀ k, g k = ∑ j ∈ s, c j • g (k - (j + 1 : ℤ)) := by
  classical
  intro entry g
  let L := laurentToEulerStage ω degx pos n
  let d (k a : ℤ) := u k a - v k a
  let t (r k : ℤ) := (x * L (LaurentPolynomial.T r)) ⊗ₜ[ℂ] d k (r - k)
  have fin (k : ℤ) : (Function.support (d k)).Finite := by
    refine ((hu k).union (hv k)).subset ?_
    intro a ha
    by_contra hn
    simp only [Set.mem_union, Function.mem_support, ne_eq, not_or, not_not] at hn
    exact ha (by simp [d, hn.1, hn.2])
  have ft (w : ℤ → H) (hw : (Function.support w).Finite) :
      (Function.support fun a => (x * L (LaurentPolynomial.T a)) ⊗ₜ[ℂ] w a).Finite := by
    refine hw.subset fun a ha h0 => ha ?_
    simp [h0]
  have eq (k : ℤ) : g k = ∑ᶠ r, t r k := by
    have he : entry u k - entry v k =
        ∑ᶠ a, (x * L (LaurentPolynomial.T a)) ⊗ₜ[ℂ] d k a := by
      change (∑ᶠ a, (x * L (LaurentPolynomial.T a)) ⊗ₜ[ℂ] u k a) - (∑ᶠ a, (x * L (LaurentPolynomial.T a)) ⊗ₜ[ℂ] v k a) = _
      rw [← finsum_sub_distrib (ft _ (hu k)) (ft _ (hv k))]
      simp [d, TensorProduct.tmul_sub]
    dsimp only [g]
    rw [he, map_finsum _ (ft _ (fin k)), ← finsum_comp_equiv (f := fun r => t r k) (Equiv.addRight k)]
    apply finsum_congr
    intro a
    simp only [t, Equiv.coe_addRight, add_sub_cancel_right, LinearMap.rTensor_tmul,
      LinearMap.mulRight_apply, mul_assoc, L, map_mul, LaurentPolynomial.T_add]
  intro k
  simp only [eq]
  have ht (r : ℤ) : t r k = ∑ j ∈ s, c j • t r (k - (j + 1 : ℤ)) := by
    dsimp only [t, d]
    rw [h r k, TensorProduct.tmul_sum]
    simp only [TensorProduct.tmul_smul]
  simp_rw [ht]
  rw [finsum_sum_comm]
  · exact Finset.sum_congr rfl fun j _ => (smul_finsum (c j) (fun r => t r (k - (j + 1 : ℤ)))).symm
  · intro j _
    let l := k - (j + 1 : ℤ)
    refine ((fin l).preimage (f := fun r => r - l) (by intro a _ b _ h; dsimp at h; omega)).subset ?_
    intro r hr h0
    change d l (r - l) = 0 at h0
    apply hr
    change c j • ((x * L (LaurentPolynomial.T r)) ⊗ₜ[ℂ] d l (r - l)) = 0
    simp [h0]

end HodgeAtoms
