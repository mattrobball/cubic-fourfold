module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Basic

public section

open Finset
open scoped Nat

namespace HodgeAtoms

/-- The number of functions from an `n`-element set with prescribed fibre cardinalities `k`
of total `n` is the multinomial coefficient of `k`. -/
@[blueprint "card_functions_prescribed_fibres"]
theorem card_functions_prescribed_fibres {κ : Type*} [Fintype κ] [DecidableEq κ] (n : ℕ)
    (k : κ → ℕ) (hk : ∑ i, k i = n) :
    #{σ : Fin n → κ | ∀ i, #{j | σ j = i} = k i} = Nat.multinomial univ k := by
  classical
  have hmon' : ∀ l : κ → ℕ, (∏ i, (MvPolynomial.X i : MvPolynomial κ ℕ) ^ l i) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm l) 1 := by
    intro l
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp
  have hmon : ∀ σ : Fin n → κ, (∏ j, (MvPolynomial.X (σ j) : MvPolynomial κ ℕ)) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun i => #{j | σ j = i}) 1 := by
    intro σ
    rw [← hmon', ← Finset.prod_fiberwise univ σ]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_congr rfl (g := fun _ => (MvPolynomial.X i : MvPolynomial κ ℕ))
      (fun j hj => by rw [(Finset.mem_filter.1 hj).2]), Finset.prod_const]
  have hc : ∀ (a : ℕ) (p : MvPolynomial κ ℕ) (m : κ →₀ ℕ),
      ((a : MvPolynomial κ ℕ) * p).coeff m = a * p.coeff m := by
    intro a p m
    rw [← map_natCast (MvPolynomial.C (σ := κ) (R := ℕ)) a, MvPolynomial.coeff_C_mul, Nat.cast_id]
  have h := (Fintype.sum_pow (fun i : κ => (MvPolynomial.X i : MvPolynomial κ ℕ)) n).symm.trans
    (Finset.sum_pow_eq_sum_piAntidiag univ (fun i : κ => (MvPolynomial.X i : MvPolynomial κ ℕ)) n)
  have h2 := congrArg (fun p : MvPolynomial κ ℕ => p.coeff (Finsupp.equivFunOnFinite.symm k)) h
  simp only [hmon, hmon', MvPolynomial.coeff_sum, hc, MvPolynomial.coeff_monomial,
    EmbeddingLike.apply_eq_iff_eq] at h2
  have hmem : k ∈ univ.piAntidiag n := by simp [Finset.mem_piAntidiag, hk]
  rw [Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (fun h => absurd hmem h)] at h2
  rw [Finset.card_filter]
  simpa [funext_iff] using h2

/-- Attaching branches at a marked vertex. A branch of type `c` carries `μ c` of the marks and
contributes `g c`. Summing a multilinear vertex function over all choices of branches at the `m`
half-edges and over all distributions of the marks among them, with weight one over the factorial
of the number of marks, evaluates it at the total branch series `∑ c, g c / (μ c)!`. -/
@[blueprint "marked_vertex_sum"]
theorem marked_vertex_sum {R M N β : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [Fintype β] {m : ℕ}
    (B : MultilinearMap (RingHom.id R) (fun _ : Fin m => M) N) (g : β → M) (μ : β → ℕ) :
    ∑ b : Fin m → β, algebraMap ℚ R
        ((#{σ : Fin (∑ i, μ (b i)) → Fin m | ∀ i, #{j | σ j = i} = μ (b i)} : ℚ) /
          ((∑ i, μ (b i))! : ℚ)) • B (fun i => g (b i)) =
      B (fun _ => ∑ c, algebraMap ℚ R (1 / ((μ c)! : ℚ)) • g c) := by
  classical
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hcard : #{σ : Fin (∑ i, μ (b i)) → Fin m | ∀ i, #{j | σ j = i} = μ (b i)} =
      Nat.multinomial univ fun i => μ (b i) := by
    convert card_functions_prescribed_fibres (κ := Fin m) _ (fun i => μ (b i)) rfl
  rw [MultilinearMap.map_smul_univ, hcard]
  simp only [RingHom.id_apply]
  rw [← map_prod]
  congr 2
  have h' : (∏ i, ((μ (b i))! : ℚ)) * (Nat.multinomial univ fun i => μ (b i) : ℚ) =
      ((∑ i, μ (b i))! : ℚ) := by exact_mod_cast Nat.multinomial_spec univ fun i => μ (b i)
  have h0 : ((∑ i, μ (b i))! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h1 : (∏ i, ((μ (b i))! : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast Nat.factorial_ne_zero _
  simp only [one_div, Finset.prod_inv_distrib]
  rw [div_eq_iff h0, ← h', inv_mul_cancel_left₀ h1]

end HodgeAtoms
