module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

namespace HodgeAtoms

open Polynomial

/-- One correction step at the indices of a fixed rank: the coefficients of `z ^ k`, `k ≥ 0`, of the
error are absorbed by the polynomial factor, and its coefficient of `z ^ (-1)` by the `z`-free
factor. -/
private theorem exists_triangular_step {S H : Type*} [Ring H] [Module ℂ H]
    (ρ : S → ℕ) (o : S) (c : ℂ) (hc : c ≠ 0)
    (PT : S → Submodule ℂ H) (PV : S → ℕ → Submodule ℂ H)
    (W : (S → H) → (S → H[X]) → S → ℤ → H) (G : S → ℤ → H)
    (hT : ∀ (τ τ' : S → H) (v v' : S → H[X]),
      (∀ s, τ s ∈ PT s) → (∀ s k, (v s).coeff k ∈ PV s k) →
      (∀ s, τ' s ∈ PT s) → (∀ s k, (v' s).coeff k ∈ PV s k) →
      τ o = 0 → τ' o = 0 → v o = C (c • (1 : H)) → v' o = C (c • (1 : H)) →
      ∀ s, s ≠ o → (∀ s', ρ s' < ρ s → τ' s' = τ s' ∧ v' s' = v s') → ∀ z : ℤ,
        W τ' v' s z = W τ v s z +
          (if 0 ≤ z then (v' s).coeff z.toNat - (v s).coeff z.toNat
            else if z = -1 then c • (τ' s - τ s) else 0))
    (hWmem : ∀ (τ : S → H) (v : S → H[X]), (∀ s, τ s ∈ PT s) → (∀ s k, (v s).coeff k ∈ PV s k) →
      τ o = 0 → v o = C (c • (1 : H)) →
      ∀ s, W τ v s (-1) ∈ PT s ∧ (∀ k : ℕ, W τ v s k ∈ PV s k) ∧
        ∃ M : ℕ, ∀ k : ℕ, M ≤ k → W τ v s k = 0)
    (hGmem : ∀ s, G s (-1) ∈ PT s ∧ (∀ k : ℕ, G s k ∈ PV s k) ∧
      ∃ M : ℕ, ∀ k : ℕ, M ≤ k → G s k = 0)
    (hstep : ∀ (τ : S → H) (v : S → H[X]), (∀ s, τ s ∈ PT s) → (∀ s k, (v s).coeff k ∈ PV s k) →
      τ o = 0 → v o = C (c • (1 : H)) →
      ∀ s, s ≠ o → (∀ s', ρ s' < ρ s → ∀ z, W τ v s' z = G s' z) →
        ∀ z : ℤ, z ≤ -2 → G s z = W τ v s z)
    (n : ℕ) (τ : S → H) (v : S → H[X])
    (hτ : ∀ s, τ s ∈ PT s) (hv : ∀ s k, (v s).coeff k ∈ PV s k)
    (hτo : τ o = 0) (hvo : v o = C (c • (1 : H)))
    (hWo : ∀ (τ : S → H) (v : S → H[X]), (∀ s, τ s ∈ PT s) → (∀ s k, (v s).coeff k ∈ PV s k) →
      τ o = 0 → v o = C (c • (1 : H)) → ∀ z, W τ v o z = G o z)
    (heq : ∀ s, ρ s < n → ∀ z, W τ v s z = G s z) :
    ∃ (τ' : S → H) (v' : S → H[X]),
      ((∀ s, τ' s ∈ PT s) ∧ (∀ s k, (v' s).coeff k ∈ PV s k) ∧ τ' o = 0 ∧
        v' o = C (c • (1 : H)) ∧ ∀ s, ρ s < n + 1 → ∀ z, W τ' v' s z = G s z) ∧
      ∀ s, ρ s ≠ n → τ' s = τ s ∧ v' s = v s := by
  classical
  -- the polynomial absorbing the nonnegative part of the error
  have hpoly : ∀ s, ∃ p : H[X], ∀ k : ℕ, p.coeff k = G s k - W τ v s k := by
    intro s
    obtain ⟨M, hM⟩ := (hWmem τ v hτ hv hτo hvo s).2.2
    obtain ⟨M', hM'⟩ := (hGmem s).2.2
    refine ⟨∑ k ∈ Finset.range (max M M'), monomial k (G s k - W τ v s k), fun k => ?_⟩
    rw [finsetSum_coeff]
    have hm : ∀ x : ℕ, (monomial x (G s x - W τ v s x)).coeff k =
        if x = k then G s x - W τ v s x else 0 := fun x => by
      rw [coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_congr rfl fun x _ => hm x, Finset.sum_ite_eq']
    simp only [Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [not_lt, max_le_iff] at h
      rw [hM k h.1, hM' k h.2, sub_zero]
  choose p hp using hpoly
  let τ' : S → H := fun s => if ρ s = n ∧ s ≠ o then τ s + c⁻¹ • (G s (-1) - W τ v s (-1)) else τ s
  let v' : S → H[X] := fun s => if ρ s = n ∧ s ≠ o then v s + p s else v s
  have hτ' : ∀ s, τ' s ∈ PT s := fun s => by
    dsimp only [τ']
    split_ifs
    · exact add_mem (hτ s) (Submodule.smul_mem _ _
        (sub_mem (hGmem s).1 (hWmem τ v hτ hv hτo hvo s).1))
    · exact hτ s
  have hv' : ∀ s k, (v' s).coeff k ∈ PV s k := fun s k => by
    dsimp only [v']
    split_ifs
    · rw [coeff_add, hp]
      exact add_mem (hv s k) (sub_mem ((hGmem s).2.1 k) ((hWmem τ v hτ hv hτo hvo s).2.1 k))
    · exact hv s k
  have hτ'o : τ' o = 0 := by
    dsimp only [τ']
    rw [ite_eq_right fun h => h.2 rfl, hτo]
  have hv'o : v' o = C (c • (1 : H)) := by
    dsimp only [v']
    rw [ite_eq_right fun h => h.2 rfl, hvo]
  have hoff : ∀ s, ρ s ≠ n → τ' s = τ s ∧ v' s = v s := fun s hs => by
    dsimp only [τ', v']
    rw [ite_eq_right fun h => hs h.1, ite_eq_right fun h => hs h.1]
    exact ⟨rfl, rfl⟩
  refine ⟨τ', v', ⟨hτ', hv', hτ'o, hv'o, fun s hs z => ?_⟩, hoff⟩
  by_cases hso : s = o
  · rw [hso]
    exact hWo τ' v' hτ' hv' hτ'o hv'o z
  have hbelow : ∀ s', ρ s' < ρ s → τ' s' = τ s' ∧ v' s' = v s' := fun s' h => hoff s' (by omega)
  rw [hT τ τ' v v' hτ hv hτ' hv' hτo hτ'o hvo hv'o s hso hbelow z]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | hn
  · obtain ⟨h1, h2⟩ := hoff s hlt.ne
    rw [h1, h2, sub_self, sub_self, smul_zero, ite_self, ite_self, add_zero, heq s hlt]
  · have h1 : τ' s = τ s + c⁻¹ • (G s (-1) - W τ v s (-1)) := ite_eq_left ⟨hn, hso⟩
    have h2 : v' s = v s + p s := ite_eq_left ⟨hn, hso⟩
    split_ifs with hz hz1
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hz
      rw [h2, Int.toNat_natCast, coeff_add, add_sub_cancel_left, hp, add_sub_cancel]
    · rw [h1, hz1, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hc, one_smul, add_sub_cancel]
    · rw [add_zero]
      exact (hstep τ v hτ hv hτo hvo s hso (fun s' h => heq s' (by omega)) z (by omega)).symm

/-- Solving a triangular family of equations rank by rank. `W τ v` depends on a `z`-free family `τ`
and a polynomial family `v`, and at each index `s ≠ o` its value changes, when `τ` and `v` change
only at indices of rank at least that of `s`, by the change of `v s` plus `z⁻¹ c` times the change
of `τ s`. A target `G` with the right value at `o` is then attained as soon as, at each index, the
error left by any pair which is correct at the lower ranks has no coefficient of `z ^ j` with
`j ≤ -2`. The submodules `PT` and `PV` record the support and the homogeneity of the two factors. -/
theorem exists_solution_of_triangular {S H : Type*} [Ring H] [Module ℂ H]
    (ρ : S → ℕ) (o : S) (c : ℂ) (hc : c ≠ 0)
    (PT : S → Submodule ℂ H) (PV : S → ℕ → Submodule ℂ H)
    (hone : ∀ k, (C (c • (1 : H)) : H[X]).coeff k ∈ PV o k)
    (W : (S → H) → (S → H[X]) → S → ℤ → H) (G : S → ℤ → H)
    (hWo : ∀ (τ : S → H) (v : S → H[X]), (∀ s, τ s ∈ PT s) → (∀ s k, (v s).coeff k ∈ PV s k) →
      τ o = 0 → v o = C (c • (1 : H)) → ∀ z, W τ v o z = G o z)
    (hT : ∀ (τ τ' : S → H) (v v' : S → H[X]),
      (∀ s, τ s ∈ PT s) → (∀ s k, (v s).coeff k ∈ PV s k) →
      (∀ s, τ' s ∈ PT s) → (∀ s k, (v' s).coeff k ∈ PV s k) →
      τ o = 0 → τ' o = 0 → v o = C (c • (1 : H)) → v' o = C (c • (1 : H)) →
      ∀ s, s ≠ o → (∀ s', ρ s' < ρ s → τ' s' = τ s' ∧ v' s' = v s') → ∀ z : ℤ,
        W τ' v' s z = W τ v s z +
          (if 0 ≤ z then (v' s).coeff z.toNat - (v s).coeff z.toNat
            else if z = -1 then c • (τ' s - τ s) else 0))
    (hWmem : ∀ (τ : S → H) (v : S → H[X]), (∀ s, τ s ∈ PT s) → (∀ s k, (v s).coeff k ∈ PV s k) →
      τ o = 0 → v o = C (c • (1 : H)) →
      ∀ s, W τ v s (-1) ∈ PT s ∧ (∀ k : ℕ, W τ v s k ∈ PV s k) ∧
        ∃ M : ℕ, ∀ k : ℕ, M ≤ k → W τ v s k = 0)
    (hGmem : ∀ s, G s (-1) ∈ PT s ∧ (∀ k : ℕ, G s k ∈ PV s k) ∧
      ∃ M : ℕ, ∀ k : ℕ, M ≤ k → G s k = 0)
    (hstep : ∀ (τ : S → H) (v : S → H[X]), (∀ s, τ s ∈ PT s) → (∀ s k, (v s).coeff k ∈ PV s k) →
      τ o = 0 → v o = C (c • (1 : H)) →
      ∀ s, s ≠ o → (∀ s', ρ s' < ρ s → ∀ z, W τ v s' z = G s' z) →
        ∀ z : ℤ, z ≤ -2 → G s z = W τ v s z) :
    ∃ (τ : S → H) (v : S → H[X]), (∀ s, τ s ∈ PT s) ∧ (∀ s k, (v s).coeff k ∈ PV s k) ∧
      τ o = 0 ∧ v o = C (c • (1 : H)) ∧ ∀ s z, W τ v s z = G s z := by
  classical
  let P : ℕ → (S → H) × (S → H[X]) → Prop := fun n q =>
    (∀ s, q.1 s ∈ PT s) ∧ (∀ s k, (q.2 s).coeff k ∈ PV s k) ∧ q.1 o = 0 ∧
      q.2 o = C (c • (1 : H)) ∧ ∀ s, ρ s < n → ∀ z, W q.1 q.2 s z = G s z
  have hstart : P 0 (fun _ => 0, fun s => if s = o then C (c • (1 : H)) else 0) := by
    refine ⟨fun s => zero_mem _, fun s k => ?_, rfl, ite_eq_left rfl, fun s hs => absurd hs (by omega)⟩
    dsimp only
    split_ifs with h
    · rw [h]
      exact hone k
    · rw [coeff_zero]
      exact zero_mem _
  have hnext : ∀ (n : ℕ) (q : {q // P n q}), ∃ q' : {q // P (n + 1) q},
      ∀ s, ρ s ≠ n → q'.1.1 s = q.1.1 s ∧ q'.1.2 s = q.1.2 s := by
    rintro n ⟨⟨τ, v⟩, hτ, hv, hτo, hvo, heq⟩
    obtain ⟨τ', v', h, hoff⟩ := exists_triangular_step ρ o c hc PT PV W G hT hWmem hGmem hstep n τ v
      hτ hv hτo hvo hWo heq
    exact ⟨⟨(τ', v'), h⟩, hoff⟩
  choose f hf using hnext
  let Q : ∀ n, {q // P n q} := fun n => Nat.rec ⟨_, hstart⟩ f n
  have hQ : ∀ n s, ρ s ≠ n → (Q (n + 1)).1.1 s = (Q n).1.1 s ∧ (Q (n + 1)).1.2 s = (Q n).1.2 s :=
    fun n s hs => hf n (Q n) s hs
  have hstable : ∀ s n, ρ s + 1 ≤ n →
      (Q n).1.1 s = (Q (ρ s + 1)).1.1 s ∧ (Q n).1.2 s = (Q (ρ s + 1)).1.2 s := by
    intro s n hn
    induction n, hn using Nat.le_induction with
    | base => exact ⟨rfl, rfl⟩
    | succ n hn ih =>
      obtain ⟨h1, h2⟩ := hQ n s (by omega)
      exact ⟨h1.trans ih.1, h2.trans ih.2⟩
  let τ : S → H := fun s => (Q (ρ s + 1)).1.1 s
  let v : S → H[X] := fun s => (Q (ρ s + 1)).1.2 s
  have hτ : ∀ s, τ s ∈ PT s := fun s => (Q (ρ s + 1)).2.1 s
  have hv : ∀ s k, (v s).coeff k ∈ PV s k := fun s k => (Q (ρ s + 1)).2.2.1 s k
  have hτo : τ o = 0 := (Q (ρ o + 1)).2.2.2.1
  have hvo : v o = C (c • (1 : H)) := (Q (ρ o + 1)).2.2.2.2.1
  refine ⟨τ, v, hτ, hv, hτo, hvo, fun s z => ?_⟩
  by_cases hso : s = o
  · rw [hso]
    exact hWo τ v hτ hv hτo hvo z
  obtain ⟨h1, h2, h3, h4, h5⟩ := (Q (ρ s + 1)).2
  have key := hT _ τ _ v h1 h2 hτ hv h3 hτo h4 hvo s hso
    (fun s' hs' => ⟨(hstable s' (ρ s + 1) (by omega)).1.symm,
      (hstable s' (ρ s + 1) (by omega)).2.symm⟩) z
  rw [key, h5 s (Nat.lt_succ_self _) z]
  show G s z + (if 0 ≤ z then (v s).coeff z.toNat - (v s).coeff z.toNat
    else if z = -1 then c • (τ s - τ s) else 0) = G s z
  rw [sub_self, sub_self, smul_zero, ite_self, ite_self, add_zero]

end HodgeAtoms
