module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.Height
import Mathlib.Tactic.Ring.Basic

public section

namespace HodgeAtoms

/-- The exponent of a prime element in a domain element dividing a monomial-like
element `t = π ^ N * U` with `π` not dividing `U` is attained at some `b ≤ N` with
quotient not divisible by `π`. -/
theorem exists_prime_pow_mul_not_dvd_of_dvd {B : Type*} [CommRing B] [IsDomain B]
    {π f t : B} (hπ : Prime π) {N : ℕ} {U : B} (ht : t = π ^ N * U) (htU : ¬ π ∣ U)
    (hfdvd : f ∣ t) :
    ∃ b ≤ N, ∃ W : B, f = π ^ b * W ∧ ¬ π ∣ W := by
  have hbound : ∀ m : ℕ, π ^ m ∣ f → m ≤ N := by
    intro m hm
    by_contra hlt
    push Not at hlt
    obtain ⟨k, rfl⟩ : ∃ k, m = N + (k + 1) := ⟨m - N - 1, by omega⟩
    have hdvd : π ^ (N + (k + 1)) ∣ π ^ N * U := by
      rw [← ht]
      exact hm.trans hfdvd
    rw [pow_add] at hdvd
    have hπN : π ^ N ≠ 0 := pow_ne_zero N hπ.ne_zero
    have hdvdU : π ^ (k + 1) ∣ U := (mul_dvd_mul_iff_left hπN).mp hdvd
    exact htU ((dvd_pow_self π (Nat.succ_ne_zero k)).trans hdvdU)
  classical
  set s := (Finset.range (N + 1)).filter (fun m => π ^ m ∣ f) with hs
  have hsne : s.Nonempty := by
    refine ⟨0, ?_⟩
    simp [hs]
  set b := s.max' hsne with hb
  have hbmem : b ∈ s := s.max'_mem hsne
  have hbdvd : π ^ b ∣ f := (Finset.mem_filter.mp hbmem).2
  have hbN : b ≤ N := by
    have h1 := (Finset.mem_filter.mp hbmem).1
    simp only [Finset.mem_range] at h1
    omega
  obtain ⟨W, hW⟩ := hbdvd
  refine ⟨b, hbN, W, hW, ?_⟩
  intro hπW
  obtain ⟨z, hz⟩ := hπW
  have hdvd1 : π ^ (b + 1) ∣ f := by
    refine ⟨z, ?_⟩
    rw [hW, hz, pow_succ]
    ring
  have hle : b + 1 ≤ N := hbound (b + 1) hdvd1
  have hmem : b + 1 ∈ s := by
    simp only [hs, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hdvd1⟩
  have hle2 : b + 1 ≤ b := Finset.le_max' s (b + 1) hmem
  omega

end HodgeAtoms
