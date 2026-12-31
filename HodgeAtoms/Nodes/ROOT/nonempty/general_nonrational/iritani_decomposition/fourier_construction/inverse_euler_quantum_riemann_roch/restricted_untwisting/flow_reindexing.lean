module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

/-- Two initial segments outside of which a function vanishes give the same sum. -/
theorem sum_range_eq_of_vanish {T : Type*} [AddCommMonoid T] {a b : ℕ} (f : ℕ → T)
    (ha : ∀ j, a ≤ j → f j = 0) (hb : ∀ j, b ≤ j → f j = 0) :
    ∑ j ∈ Finset.range a, f j = ∑ j ∈ Finset.range b, f j := by
  rcases le_total a b with h | h
  · exact Finset.sum_subset (Finset.range_subset_range.mpr h) fun j _ hj =>
      ha j (by simpa using hj)
  · exact (Finset.sum_subset (Finset.range_subset_range.mpr h) fun j _ hj =>
      hb j (by simpa using hj)).symm

/-- A weighted sum of finite sums, with the sums exchanged. -/
theorem sum_mul_sum_exchange {R α β : Type*} [CommRing R] (t : Finset β) (s : Finset α) (a : β → R)
    (F : α → β → R) :
    ∑ e ∈ t, a e * ∑ x ∈ s, F x e = ∑ x ∈ s, ∑ e ∈ t, a e * F x e := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_mul_const_exchange {R β : Type*} [CommRing R] (t : Finset β) (a : β → R) (r : R)
    (F : β → R) : ∑ e ∈ t, a e * (r * F e) = r * ∑ e ∈ t, a e * F e := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _

theorem sum_mul_mul_sum_exchange {R α β : Type*} [CommRing R] (t : Finset β) (s : Finset α)
    (a g : β → R) (F : α → β → R) :
    ∑ e ∈ t, a e * (g e * ∑ x ∈ s, F x e) = ∑ x ∈ s, ∑ e ∈ t, a e * (g e * F x e) := by
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_mul_mul_const_exchange {R β : Type*} [CommRing R] (t : Finset β) (a g : β → R) (r : R)
    (F : β → R) : ∑ e ∈ t, a e * (g e * (r * F e)) = r * ∑ e ∈ t, a e * (g e * F e) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun e _ => by ring

/-- Reindexing a shift of the mode `k` by `j - 1` through the resulting mode. -/
theorem sum_shift_modes {T : Type*} [AddCommMonoid T] {N B : ℕ} (k : ℕ) (g : ℕ → ℕ → T)
    (hN : ∀ j a, N < j → g j a = 0) (hB : ∀ j a, B ≤ a → g j a = 0) :
    ∑ j ∈ Finset.range (N + 1), (if 1 ≤ k + j then g j (k + j - 1) else 0) =
      ∑ a : Fin B, if k ≤ (a : ℕ) + 1 then g (a + 1 - k) a else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun a => if k ≤ a + 1 then g (a + 1 - k) a else 0) B]
  have hpos : ∀ j, (if 1 ≤ k + j then g j (k + j - 1) else 0) ≠ 0 → 1 ≤ k + j := fun j h => by
    by_contra h'
    exact h (ite_eq_right h')
  refine Finset.sum_bij_ne_zero (fun j _ _ => k + j - 1) ?_ ?_ ?_ ?_
  · intro j _ h
    have h1 := hpos j h
    rw [ite_eq_left h1] at h
    by_contra hlt
    exact h (hB _ _ (by simpa using hlt))
  · intro j₁ _ h₁ j₂ _ h₂ h
    have h3 := hpos _ h₁
    have h4 := hpos _ h₂
    omega
  · intro a ha h
    have hk : k ≤ a + 1 := by
      by_contra h'
      exact h (ite_eq_right h')
    rw [ite_eq_left hk] at h
    have hj : k + (a + 1 - k) - 1 = a := by omega
    have h1 : 1 ≤ k + (a + 1 - k) := by omega
    refine ⟨a + 1 - k, ?_, ?_, hj⟩
    · by_contra hlt
      exact h (hN _ _ (by rw [Finset.mem_range] at hlt; omega))
    · rw [ite_eq_left h1, hj]
      exact h
  · intro j _ h
    have h1 := hpos j h
    have h2 : k ≤ k + j - 1 + 1 := by omega
    have h3 : k + j - 1 + 1 - k = j := by omega
    rw [ite_eq_left h1, ite_eq_left h2, h3]

/-- Reindexing the powers of `ψ` on the two sides of a node. -/
theorem sum_node_modes {T : Type*} [AddCommMonoid T] {N B : ℕ} (g : ℕ → ℕ → T)
    (hN : ∀ j m, N < j → g j m = 0) (hB : ∀ j m, B ≤ j - 2 - m → g j m = 0) :
    ∑ j ∈ Finset.range (N + 1), ∑ m ∈ Finset.range (j - 1), g j m =
      ∑ a : Fin B, ∑ x ∈ Finset.range N, g (a + 2 + x) x := by
  rw [Fin.sum_univ_eq_sum_range (fun a => ∑ x ∈ Finset.range N, g (a + 2 + x) x) B,
    Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero (fun p _ _ => ⟨p.1 - 2 - p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨j, m⟩ hp h
    simp only [Finset.mem_sigma, Finset.mem_range] at hp h ⊢
    refine ⟨?_, by omega⟩
    by_contra hlt
    exact h (hB _ _ (by omega))
  · rintro ⟨j₁, m₁⟩ h₁ _ ⟨j₂, m₂⟩ h₂ _ h
    simp only [Finset.mem_sigma, Finset.mem_range, Sigma.mk.injEq, heq_eq_eq] at h₁ h₂ h ⊢
    omega
  · rintro ⟨a, x⟩ hp h
    simp only [Finset.mem_sigma, Finset.mem_range] at hp h
    have hle : a + 2 + x ≤ N := by
      by_contra hlt
      exact h (hN _ _ (by omega))
    refine ⟨⟨a + 2 + x, x⟩, ?_, h, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      omega
    · simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
      omega
  · rintro ⟨j, m⟩ hp h
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    rw [show j - 2 - m + 2 + m = j by omega]

/-- The sum over a truncated monoid of the sums over binary splittings is the product of the
sums. -/
theorem sum_splittings_mul {T Γ : Type*} [Ring T] [AddCommMonoid Γ] [DecidableEq Γ]
    (Dn : Finset Γ) (hDn : ∀ a b, a + b ∈ Dn → a ∈ Dn ∧ b ∈ Dn) (Q : Γ → T)
    (hQ : ∀ d, d ∉ Dn → Q d = 0) (hQm : ∀ a b, Q a * Q b = Q (a + b))
    (hQc : ∀ d s, Q d * s = s * Q d) (sp : Γ → Finset (Γ × Γ))
    (hsp : ∀ d x, x ∈ sp d ↔ x.1 + x.2 = d) (F G : Γ → T) :
    ∑ d ∈ Dn, Q d * ∑ x ∈ sp d, F x.1 * G x.2 =
      (∑ d ∈ Dn, Q d * F d) * ∑ d ∈ Dn, Q d * G d := by
  have h1 : (∑ d ∈ Dn, Q d * F d) * ∑ d ∈ Dn, Q d * G d =
      ∑ x ∈ Dn ×ˢ Dn, Q (x.1 + x.2) * (F x.1 * G x.2) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hQm, mul_assoc, ← mul_assoc (F x.1), ← hQc x.2, mul_assoc, mul_assoc]
  have h2 : ∑ x ∈ Dn ×ˢ Dn, Q (x.1 + x.2) * (F x.1 * G x.2) =
      ∑ x ∈ (Dn ×ˢ Dn).filter (fun x => x.1 + x.2 ∈ Dn), Q (x.1 + x.2) * (F x.1 * G x.2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hx' => ?_
    rw [hQ _ fun h => hx' (Finset.mem_filter.mpr ⟨hx, h⟩), zero_mul]
  rw [h1, h2, ← Finset.sum_fiberwise_of_maps_to (t := Dn) (g := fun x : Γ × Γ => x.1 + x.2)
    fun x hx => (Finset.mem_filter.mp hx).2]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr ?_ fun x hx => ?_
  · ext x
    simp only [hsp, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro rfl
      exact ⟨⟨hDn _ _ hd, hd⟩, rfl⟩
    · exact fun h => h.2
  · rw [(Finset.mem_filter.mp hx).2]

end HodgeAtoms.QRR
