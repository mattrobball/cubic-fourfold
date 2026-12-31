module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.projective_birational_blowup.colon_ideal
public import Hironaka.Scheme.BlowUp.Invertible
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Ring

public section

universe u

namespace HodgeAtoms

/-- An invertible ideal that is the image of a linear map without common denominator is the unit
ideal. -/
theorem range_eq_top_of_isInvertible {R N K : Type u} [CommRing R] [IsDomain R] [AddCommGroup N]
    [Module R N] [Module.Finite R N] [Field K] [Algebra R K] [FaithfulSMul R K] (k : N →ₗ[R] R)
    (J : Ideal R) (hJk : J = LinearMap.range k)
    (h : ∀ c : K, (∀ n, c * algebraMap R K (k n) ∈ (algebraMap R K).range) →
      c ∈ (algebraMap R K).range) (hJ : J.IsInvertible) : J = ⊤ := by
  classical
  by_contra hne
  obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal J hne
  obtain ⟨s, hs, a, ha, hmap, hreg⟩ := hJ ⟨p, hp.isPrime⟩
  have hinj := FaithfulSMul.algebraMap_injective R K
  have hs0 : s ≠ 0 := fun h0 => hs (h0 ▸ p.zero_mem)
  have hinj' : Function.Injective (algebraMap R (Localization.Away s)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hs0)
  have : Nontrivial (Localization.Away s) := hinj'.nontrivial
  have ha0 : algebraMap R K a ≠ 0 := by
    intro h0
    have h1 : a = 0 := hinj (h0.trans (map_zero _).symm)
    exact nonZeroDivisors.ne_zero hreg (by rw [h1, map_zero])
  have hpow : ∀ n : N, ∃ (e : ℕ) (x : R), s ^ e * k n = x * a := by
    intro n
    have h1 : algebraMap R (Localization.Away s) (k n) ∈
        Ideal.span {algebraMap R (Localization.Away s) a} := by
      rw [← hmap]
      exact Ideal.mem_map_of_mem _ (hJk ▸ LinearMap.mem_range_self k n)
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨e, x, hx⟩ := IsLocalization.Away.surj s y
    refine ⟨e, x, hinj' ?_⟩
    rw [map_mul, map_mul, ← hx, map_pow, ← hy]
    ring
  choose e x hx using hpow
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := R) (M := N)
  obtain ⟨z, hz⟩ := h (algebraMap R K s ^ (∑ n ∈ t, e n) / algebraMap R K a) fun n => by
    refine mul_mem_range_of_span ht (Algebra.linearMap R K ∘ₗ k) _ (fun m hm => ?_) n
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le
      (Finset.single_le_sum (fun i _ => Nat.zero_le (e i)) hm)
    refine ⟨s ^ d * x m, ?_⟩
    rw [LinearMap.comp_apply, Algebra.linearMap_apply, div_mul_eq_mul_div, eq_div_iff ha0,
      ← map_pow, ← map_mul, ← map_mul, hd, pow_add]
    congr 1
    rw [mul_assoc, ← hx]
    ring
  have h2 : s ^ (∑ n ∈ t, e n) = z * a := hinj (by
    rw [map_mul, hz, map_pow, div_mul_cancel₀ _ ha0])
  exact hs (hp.isPrime.mem_of_pow_mem _ (h2 ▸ p.mul_mem_left z (hle ha)))

end HodgeAtoms
