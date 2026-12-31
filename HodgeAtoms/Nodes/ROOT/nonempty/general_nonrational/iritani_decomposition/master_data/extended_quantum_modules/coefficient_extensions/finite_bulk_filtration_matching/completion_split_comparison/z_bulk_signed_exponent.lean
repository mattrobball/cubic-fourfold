module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.WithBot

public section

open scoped Classical

namespace HodgeAtoms

private def zBulkEvenInclusion {L : ℕ} (e : Fin L → ℕ) :
    {i : Fin L // Even (e i)} ↪ WithBot (Fin L) :=
  (Function.Embedding.subtype _).trans Function.Embedding.coeWithBot

/-- Encode the z power, even bulk powers, and selected odd bulk variables together. -/
@[blueprint "z_bulk_signed_exponent"]
noncomputable def zBulkSignedExponent {M : Type*} {L : ℕ} (e : Fin L → ℕ)
    (m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)})) :
    WithBot (Fin L) →₀ ℕ :=
  Finsupp.single ⊥ m.1.1 + m.2.1.embDomain (zBulkEvenInclusion e) +
    ∑ i ∈ m.2.2, Finsupp.single (↑i.1 : WithBot (Fin L)) 1

theorem zBulkSignedExponent_def {M : Type*} {L : ℕ} (e : Fin L → ℕ)
    (m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)})) :
    zBulkSignedExponent e m =
      Finsupp.single (⊥ : WithBot (Fin L)) m.1.1 +
        m.2.1.embDomain
          (⟨fun i => (i.1 : WithBot (Fin L)), fun _ _ h =>
            Subtype.ext (WithBot.coe_injective h)⟩ :
            {i : Fin L // Even (e i)} ↪ WithBot (Fin L)) +
        ∑ i ∈ m.2.2, Finsupp.single (↑i.1 : WithBot (Fin L)) 1 := by
  rfl

private theorem zBulkSignedExponent_odd {M : Type*} {L : ℕ} (e : Fin L → ℕ)
    (m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)}))
    (i : {i : Fin L // Odd (e i)}) :
    zBulkSignedExponent e m (↑i.1 : WithBot (Fin L)) =
      if i ∈ m.2.2 then 1 else 0 := by
  simp only [zBulkSignedExponent, Finsupp.add_apply, Finsupp.finsetSum_apply]
  have hBot : Finsupp.single (⊥ : WithBot (Fin L)) m.1.1 (↑i.1) = 0 :=
    Finsupp.single_eq_of_ne WithBot.coe_ne_bot
  have hEven : m.2.1.embDomain (zBulkEvenInclusion e) (↑i.1) = 0 := by
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨a, ha⟩
    have hval : a.1 = i.1 := WithBot.coe_injective ha
    exact (Nat.not_even_iff_odd.mpr i.2) (hval ▸ a.2)
  have hOdd : ∑ k ∈ m.2.2, Finsupp.single (↑k.1 : WithBot (Fin L)) 1 (↑i.1) =
      if i ∈ m.2.2 then 1 else 0 := by
    by_cases hi : i ∈ m.2.2
    · simp only [hi, ↓reduceIte]
      rw [Finset.sum_eq_single i]
      · exact Finsupp.single_eq_same
      · intro k _ hki
        apply Finsupp.single_eq_of_ne
        intro heq
        exact hki (Subtype.ext (WithBot.coe_injective heq).symm)
      · intro hnot
        exact absurd hi hnot
    · simp only [hi, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k hk
      apply Finsupp.single_eq_of_ne
      intro heq
      have hki : i = k := Subtype.ext (WithBot.coe_injective heq)
      exact hi (hki ▸ hk)
  rw [hBot, hEven, hOdd, zero_add, zero_add]

/-- At every coordinate whose parity marker is 1 (the bottom z coordinate has
marker 0; a bulk coordinate `k` has marker `(e k : ZMod 2)`), the signed
exponent is at most one. -/
theorem zBulkSignedExponent_admissible {M : Type*} {L : ℕ} (e : Fin L → ℕ)
    (m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)}))
    (i : WithBot (Fin L))
    (hi : Option.elim i 0 (fun k => (e k : ZMod 2)) = 1) :
    zBulkSignedExponent e m i ≤ 1 := by
  cases i with
  | bot => exact (zero_ne_one hi).elim
  | coe k =>
    change (e k : ZMod 2) = 1 at hi
    have hodd : Odd (e k) := Nat.odd_iff.mpr (by
      simpa using (ZMod.natCast_eq_natCast_iff' (e k) 1 2).mp hi)
    have hval := zBulkSignedExponent_odd e m ⟨k, hodd⟩
    change zBulkSignedExponent e m
      (↑(⟨k, hodd⟩ : {i : Fin L // Odd (e i)}).1 : WithBot (Fin L)) ≤ 1
    rw [hval]
    split <;> decide

end HodgeAtoms
