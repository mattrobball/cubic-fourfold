module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.leg.api
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Algebra.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

public section
namespace HodgeAtoms
open Finset
open scoped Classical

variable {Γ ν : Type} [AddCommMonoid Γ] {N : ℕ}
    (δ : Fin N → ℕ) (src dual : Fin N → ν → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → Fin N) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)

/-- A surviving leg transports the parity of its word to its central basis index. -/
theorem bigJFixed_leg_parity_coord (deg : ν → ℕ)
    (hs : ∀ l r, deg r % 2 ≠ δ l % 2 → src l r = 0)
    (hu : ∀ l r, deg r % 2 ≠ δ l % 2 → dual l r = 0)
    (hD : ∀ m d, (d ≠ 0 ∨ 3 ≤ m+1) → ∀ idx k l,
      D m d idx k l ≠ 0 → Even (∑ i, δ (idx i)))
    (m : ℕ) (d : Γ) (k : Fin m → ℕ) (t : ℕ) (w : Fin m → Fin N) (r : ν)
    (h : bigJFixed_leg δ src dual D m d k t w r ≠ 0) :
    deg r % 2 = (∑ i, δ (w i)) % 2 := by
  rw [bigJFixed_leg_def] at h
  split_ifs at h with h1 h0
  · obtain ⟨rfl,rfl⟩ := h1
    simp only [Fin.sum_univ_one]
    by_contra hn
    apply h
    dsimp only
    split
    · exact hs _ _ hn
    · rfl
  · contradiction
  · have hd : d ≠ 0 ∨ 3 ≤ m+1 := by
      by_cases e : d = 0
      · simp only [e,and_true] at h1 h0
        right; omega
      · exact Or.inl e
    by_contra hn
    apply h
    apply mul_eq_zero_of_right
    refine sum_eq_zero fun l _ => ?_
    by_cases hl : deg r % 2 = δ l % 2
    · have hz : D m d (Fin.snoc (α := fun _ => Fin N) w l) k t = 0 := by
        by_contra hne
        have he := hD m d hd _ k t hne
        rw [Fin.sum_univ_castSucc] at he
        simp only [Fin.snoc_last,Fin.snoc_castSucc,Nat.even_iff] at he
        omega
      rw [hz,mul_zero,zero_mul]
    · rw [hu _ _ hl,mul_zero]

/-- Summing matching table rows gives the signed word expansion, also for
a free marking or an omitted stable row. -/
theorem bigJFixed_matched_leg {R : Type} [Ring R] [Algebra ℂ R]
    (a : LaurentPolynomial ℂ →ₐ[ℂ] R) (Q : Γ → R) (hQ : Q 0 = 1)
    (x : ℕ → Fin N → R)
    (factors : ∀ m, (Fin m → ℕ) → (Fin m → Fin N) → R)
    (one : ∀ k w, factors 1 k w = x (k 0) (w 0))
    (r : ν) (raw : (Σ m : ℕ, Γ × (Fin m → ℕ)) → ℕ → R) (input : ℕ → R)
    (free : ∀ t, input t = ∑ l, x t l * a (src l r))
    (branch : ∀ m d k t, (d ≠ 0 ∨ 3 ≤ m+1) →
      raw ⟨m,d,k⟩ t = ((-1 : ℂ)^(t + ∑ i, k i)) • (Q d * ∑ w : Fin m → Fin N,
        factors m k w * a (((-1 : LaurentPolynomial ℂ)^(t+1)) *
          ∑ i, (-1 : LaurentPolynomial ℂ)^(δ i) *
            D m d (Fin.snoc (α := fun _ => Fin N) w i) k t * dual i r)))
    {q : ℕ} (ix : Fin q → Σ m : ℕ, Γ × (Fin m → ℕ)) (hi : Function.Injective ix)
    (hs : ∀ u, ¬ ((ix u).1 = 0 ∧ (ix u).2.1 = 0) ∧ ¬ ((ix u).1 = 1 ∧ (ix u).2.1 = 0))
    (ho : ∀ y, (¬ (y.1 = 0 ∧ y.2.1 = 0) ∧ ¬ (y.1 = 1 ∧ y.2.1 = 0)) →
      y ∉ Set.range ix → ∀ t, raw y t = 0)
    (m : ℕ) (d : Γ) (k : Fin m → ℕ) (t : ℕ) :
    let P := Fin.snoc (α := fun _ => Prop) (fun z => ix z = ⟨m,d,k⟩)
      (m = 1 ∧ d = 0 ∧ ∀ a, k a = t)
    let g := Fin.snoc (α := fun _ => R) (fun z => raw (ix z) t) (input t)
    (∑ z, if P z then g z else 0) =
      ((-1 : ℂ)^(t + ∑ i, k i)) • (Q d * ∑ w : Fin m → Fin N,
        factors m k w * a (bigJFixed_leg δ src dual D m d k t w r)) := by
  intro P g
  rw [Fin.sum_univ_castSucc]
  simp only [P,g,Fin.snoc_castSucc,Fin.snoc_last]
  have absent (h : m = 0 ∧ d = 0 ∨ m = 1 ∧ d = 0) (z : Fin q) : ix z ≠ ⟨m,d,k⟩ := by
    intro e
    have hz := hs z
    rw [e] at hz
    exact h.elim hz.1 hz.2
  by_cases h1 : m = 1 ∧ d = 0
  · simp only [absent (Or.inr h1),ite_false,sum_const_zero,zero_add]
    obtain ⟨rfl,rfl⟩ := h1
    simp only [bigJFixed_leg_def, and_self, dite_true, true_and, Fin.forall_fin_one,
      Fin.sum_univ_one, hQ, one_mul,one]
    by_cases ht : k 0 = t
    · rw [ite_eq_left ht,ht,free, (show Even (t+t) from ⟨t,rfl⟩).neg_one_pow,one_smul]
      exact (Equiv.sum_comp (Equiv.funUnique (Fin 1) (Fin N)) (fun l => x t l * a (src l r))).symm.trans
        (sum_congr rfl fun w _ => by simp [ht])
    · simp [ht,Ne.symm ht]
  by_cases h0 : m = 0 ∧ d = 0
  · simp only [absent (Or.inl h0),ite_false,sum_const_zero,zero_add]
    rw [ite_eq_right (fun h => h1 ⟨h.1,h.2.1⟩)]
    simp only [bigJFixed_leg_def,dite_eq_right h1,ite_eq_left h0,map_zero,mul_zero,sum_const_zero,smul_zero]
  have hd : d ≠ 0 ∨ 3 ≤ m+1 := by
    by_cases e : d = 0
    · simp only [e,and_true] at h1 h0
      right; omega
    · exact Or.inl e
  rw [ite_eq_right (fun h => h1 ⟨h.1,h.2.1⟩),add_zero]
  simp only [bigJFixed_leg_def,dite_eq_right h1,ite_eq_right h0]
  rw [← branch m d k t hd]
  by_cases h : (⟨m,d,k⟩ : Σ m : ℕ, Γ × (Fin m → ℕ)) ∈ Set.range ix
  · obtain ⟨z,hz⟩ := h
    rw [sum_eq_single z,ite_eq_left hz,hz]
    · intro i _ hn
      exact ite_eq_right fun e => hn (hi (e.trans hz.symm))
    · simp
  · rw [ho _ ⟨h0,h1⟩ h]
    exact sum_eq_zero fun i _ => ite_eq_right fun e => h ⟨i,e⟩

end HodgeAtoms
