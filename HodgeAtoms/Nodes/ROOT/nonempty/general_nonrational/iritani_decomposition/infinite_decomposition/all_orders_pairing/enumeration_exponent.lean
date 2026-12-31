module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Finsupp.Fin
import Mathlib.Tactic

/-!
Bulk monomials over a numbered set of variables: the exponent of a monomial that is given by the
exponents of its even variables and the finite set of its odd variables.
-/

public section

namespace HodgeAtoms

variable {I J : Type*} (d : I → ℕ) (e : I ≃ J)

/-- A weighted sum over the exponent of a bulk monomial is the weighted sum over its even
variables plus the sum over its odd variables. -/
theorem enumerationExponent_sum {A : Type*} [AddCommMonoid A] (g : J → A)
    (ν : ({a : I // Even (d a)} →₀ ℕ) × Finset {a : I // Odd (d a)}) :
    (ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
        ∑ n ∈ ν.2, Finsupp.single (e n.val) 1).sum (fun j m => m • g j) =
      ν.1.sum (fun n m => m • g (e n.val)) + ∑ n ∈ ν.2, g (e n.val) := by
  classical
  let Λ : (J →₀ ℕ) →+ A := Finsupp.liftAddHom fun j =>
    { toFun := fun m => m • g j
      map_zero' := zero_nsmul _
      map_add' := fun a b => add_nsmul _ a b }
  have hΛ : ∀ x : J →₀ ℕ, x.sum (fun j m => m • g j) = Λ x := fun x => rfl
  have h1 : ∀ j m, Λ (Finsupp.single j m) = m • g j := fun j m =>
    Finsupp.liftAddHom_apply_single _ j m
  rw [hΛ, map_add, map_finsuppSum, map_sum]
  simp only [h1, one_smul]

/-- The value of an exponent as a weighted sum. -/
private theorem apply_eq_sum [DecidableEq J] (x : J →₀ ℕ) (j : J) :
    x j = x.sum fun j' m => m • (if j' = j then 1 else 0 : ℕ) := by
  simp [Finsupp.sum]

/-- The exponent of an even variable in a bulk monomial. -/
theorem enumerationExponent_apply_even
    (ν : ({a : I // Even (d a)} →₀ ℕ) × Finset {a : I // Odd (d a)}) (n : {a : I // Even (d a)}) :
    (ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
        ∑ n ∈ ν.2, Finsupp.single (e n.val) 1 : J →₀ ℕ) (e n.val) = ν.1 n := by
  classical
  rw [apply_eq_sum, enumerationExponent_sum d e, apply_eq_sum ν.1 n]
  have h2 : ∑ m ∈ ν.2, (if e m.val = e n.val then 1 else 0 : ℕ) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ite_eq_right fun h => ?_
    have hm : m.val = n.val := e.injective h
    exact Nat.not_even_iff_odd.mpr m.2 (hm ▸ n.2)
  rw [h2, add_zero]
  refine Finsupp.sum_congr fun m _ => ?_
  simp only [e.injective.eq_iff, Subtype.ext_iff]

/-- The exponent of an odd variable in a bulk monomial. -/
theorem enumerationExponent_apply_odd [DecidableEq {a : I // Odd (d a)}]
    (ν : ({a : I // Even (d a)} →₀ ℕ) × Finset {a : I // Odd (d a)}) (n : {a : I // Odd (d a)}) :
    (ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
        ∑ n ∈ ν.2, Finsupp.single (e n.val) 1 : J →₀ ℕ) (e n.val) = if n ∈ ν.2 then 1 else 0 := by
  classical
  rw [apply_eq_sum, enumerationExponent_sum d e]
  have h1 : (ν.1.sum fun m k => k • (if e m.val = e n.val then 1 else 0 : ℕ)) = 0 := by
    refine Finset.sum_eq_zero fun m _ => ?_
    have h : e m.val ≠ e n.val := fun h => by
      have hm : m.val = n.val := e.injective h
      exact Nat.not_even_iff_odd.mpr n.2 (hm ▸ m.2)
    simp only [ite_eq_right h, smul_zero]
  rw [h1, zero_add]
  simp only [e.injective.eq_iff, ← Subtype.ext_iff, Finset.sum_ite_eq']

/-- A bulk monomial is determined by its exponent. -/
theorem enumerationExponent_injective :
    Function.Injective fun ν : ({a : I // Even (d a)} →₀ ℕ) × Finset {a : I // Odd (d a)} =>
      ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
        ∑ n ∈ ν.2, Finsupp.single (e n.val) 1 := by
  classical
  intro ν ν' h
  refine Prod.ext (Finsupp.ext fun n => ?_) (Finset.ext fun n => ?_)
  · rw [← enumerationExponent_apply_even d e ν n, ← enumerationExponent_apply_even d e ν' n]
    exact DFunLike.congr_fun h _
  · have h1 := DFunLike.congr_fun h (e n.val)
    simp only [enumerationExponent_apply_odd d e] at h1
    by_cases hn : n ∈ ν.2 <;> by_cases hn' : n ∈ ν'.2 <;> simp [hn, hn'] at h1 ⊢

/-- The exponents of two bulk monomials add up to that of a third one exactly when the even
exponents add up and the odd variables of the third are the disjoint union of those of the first
two. -/
theorem enumerationExponent_add_eq_iff [DecidableEq {a : I // Odd (d a)}]
    (ν ν₁ ν₂ : ({a : I // Even (d a)} →₀ ℕ) × Finset {a : I // Odd (d a)}) :
    (ν₁.1.sum (fun n m => Finsupp.single (e n.val) m) + ∑ n ∈ ν₁.2, Finsupp.single (e n.val) 1) +
        (ν₂.1.sum (fun n m => Finsupp.single (e n.val) m) +
          ∑ n ∈ ν₂.2, Finsupp.single (e n.val) 1) =
      ν.1.sum (fun n m => Finsupp.single (e n.val) m) + ∑ n ∈ ν.2, Finsupp.single (e n.val) 1 ↔
      ν₁.1 + ν₂.1 = ν.1 ∧ ν₁.2 ⊆ ν.2 ∧ ν₂.2 = ν.2 \ ν₁.2 := by
  classical
  constructor
  · intro h
    have hev : ∀ n, ν₁.1 n + ν₂.1 n = ν.1 n := fun n => by
      have h1 := DFunLike.congr_fun h (e n.val)
      rwa [Finsupp.add_apply, enumerationExponent_apply_even d e, enumerationExponent_apply_even d e,
        enumerationExponent_apply_even d e] at h1
    have hodd : ∀ n, (if n ∈ ν₁.2 then 1 else 0) + (if n ∈ ν₂.2 then 1 else 0) =
        (if n ∈ ν.2 then 1 else 0 : ℕ) := fun n => by
      have h1 := DFunLike.congr_fun h (e n.val)
      rwa [Finsupp.add_apply, enumerationExponent_apply_odd d e, enumerationExponent_apply_odd d e,
        enumerationExponent_apply_odd d e] at h1
    refine ⟨Finsupp.ext hev, fun n hn => ?_, Finset.ext fun n => ?_⟩
    · have h1 := hodd n
      by_contra hn'
      simp [hn, hn'] at h1
    · have h1 := hodd n
      rw [Finset.mem_sdiff]
      by_cases h2 : n ∈ ν₁.2 <;> by_cases h3 : n ∈ ν₂.2 <;> by_cases h4 : n ∈ ν.2 <;>
        simp [h2, h3, h4] at h1 ⊢
  · rintro ⟨h1, h2, h3⟩
    refine Finsupp.ext fun j => ?_
    obtain ⟨n, rfl⟩ := e.surjective j
    rw [Finsupp.add_apply]
    rcases Nat.even_or_odd (d n) with hn | hn
    · have hv := fun ν' => enumerationExponent_apply_even d e ν' ⟨n, hn⟩
      simp only at hv
      rw [hv, hv, hv, ← h1, Finsupp.add_apply]
    · have hv := fun ν' => enumerationExponent_apply_odd d e ν' ⟨n, hn⟩
      simp only at hv
      rw [hv, hv, hv, h3]
      by_cases h4 : (⟨n, hn⟩ : {a : I // Odd (d a)}) ∈ ν₁.2
      · simp [h4, h2 h4]
      · by_cases h5 : (⟨n, hn⟩ : {a : I // Odd (d a)}) ∈ ν.2 <;> simp [h4, h5]

/-- The exponents of bulk monomials are those with exponent at most one at every odd variable. -/
theorem mem_range_enumerationExponent_iff (m : J →₀ ℕ) :
    m ∈ Set.range (fun ν : ({a : I // Even (d a)} →₀ ℕ) × Finset {a : I // Odd (d a)} =>
      ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
        ∑ n ∈ ν.2, Finsupp.single (e n.val) 1) ↔ ∀ n, Odd (d n) → m (e n) ≤ 1 := by
  classical
  constructor
  · rintro ⟨ν, rfl⟩ n hn
    have hv := enumerationExponent_apply_odd d e ν ⟨n, hn⟩
    simp only at hv ⊢
    rw [hv]
    split_ifs <;> omega
  · intro h
    refine ⟨(m.comapDomain (fun n : {a : I // Even (d a)} => e n.val)
        (e.injective.comp Subtype.val_injective).injOn,
      (m.comapDomain (fun n : {a : I // Odd (d a)} => e n.val)
        (e.injective.comp Subtype.val_injective).injOn).support), Finsupp.ext fun j => ?_⟩
    obtain ⟨n, rfl⟩ := e.surjective j
    rcases Nat.even_or_odd (d n) with hn | hn
    · refine (enumerationExponent_apply_even d e _ ⟨n, hn⟩).trans ?_
      exact Finsupp.comapDomain_apply _ _ _ _
    · refine (enumerationExponent_apply_odd d e _ ⟨n, hn⟩).trans ?_
      have h1 := h n hn
      simp only [Finsupp.mem_support_iff, Finsupp.comapDomain_apply]
      split_ifs <;> omega

end HodgeAtoms
