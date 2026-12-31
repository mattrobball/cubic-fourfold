module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_exponent
public import Mathlib.Data.Finsupp.Order

public section

open scoped Classical

namespace HodgeAtoms

/-- The value of the signed bulk exponent at the `z` coordinate is the `z` power. -/
theorem zBulkSignedExponent_bot {M : Type*} {L : ℕ} (e : Fin L → ℕ)
    (m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)})) :
    zBulkSignedExponent e m (⊥ : WithBot (Fin L)) = m.1.1 := by
  classical
  rw [zBulkSignedExponent_def]
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.single_eq_same]
  have hEven :
      m.2.1.embDomain
          (⟨fun i => (i.1 : WithBot (Fin L)), fun _ _ h =>
            Subtype.ext (WithBot.coe_injective h)⟩ :
            {i : Fin L // Even (e i)} ↪ WithBot (Fin L)) (⊥ : WithBot (Fin L)) = 0 := by
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨a, ha⟩
    exact WithBot.coe_ne_bot ha
  have hOdd : ∀ i ∈ m.2.2,
      Finsupp.single (↑i.1 : WithBot (Fin L)) (1 : ℕ) (⊥ : WithBot (Fin L)) = 0 := by
    intro i _
    exact Finsupp.single_eq_of_ne (WithBot.coe_ne_bot (a := i.1) |>.symm)
  rw [hEven, Finset.sum_eq_zero hOdd]
  simp

/-- The value of the signed bulk exponent at an even bulk coordinate is its even exponent. -/
theorem zBulkSignedExponent_even {M : Type*} {L : ℕ} (e : Fin L → ℕ)
    (m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)}))
    (i : {i : Fin L // Even (e i)}) :
    zBulkSignedExponent e m (↑i.1 : WithBot (Fin L)) = m.2.1 i := by
  classical
  rw [zBulkSignedExponent_def]
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply]
  have hBot : Finsupp.single (⊥ : WithBot (Fin L)) m.1.1 (↑i.1 : WithBot (Fin L)) = 0 :=
    Finsupp.single_eq_of_ne WithBot.coe_ne_bot
  have hEven :
      m.2.1.embDomain
          (⟨fun i => (i.1 : WithBot (Fin L)), fun _ _ h =>
            Subtype.ext (WithBot.coe_injective h)⟩ :
            {i : Fin L // Even (e i)} ↪ WithBot (Fin L)) (↑i.1 : WithBot (Fin L)) =
        m.2.1 i := by
    exact Finsupp.embDomain_apply_self
      ⟨fun i : {i : Fin L // Even (e i)} => (i.1 : WithBot (Fin L)),
        fun _ _ h => Subtype.ext (WithBot.coe_injective h)⟩ m.2.1 i
  have hOdd : ∀ j ∈ m.2.2,
      Finsupp.single (↑j.1 : WithBot (Fin L)) (1 : ℕ) (↑i.1 : WithBot (Fin L)) = 0 := by
    intro j _
    apply Finsupp.single_eq_of_ne
    intro h
    have hval : i.1 = j.1 := WithBot.coe_injective h
    exact (Nat.not_even_iff_odd.mpr j.2) (hval ▸ i.2)
  rw [hBot, hEven, Finset.sum_eq_zero hOdd]
  simp

/-- The value of the signed bulk exponent at an odd bulk coordinate is `1` when the
coordinate lies in the odd support and `0` otherwise. -/
theorem zBulkSignedExponent_odd_apply {M : Type*} {L : ℕ} (e : Fin L → ℕ)
    (m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)}))
    (i : {i : Fin L // Odd (e i)}) :
    zBulkSignedExponent e m (↑i.1 : WithBot (Fin L)) = if i ∈ m.2.2 then 1 else 0 := by
  classical
  rw [zBulkSignedExponent_def]
  simp only [Finsupp.add_apply, Finsupp.finsetSum_apply]
  have hBot : Finsupp.single (⊥ : WithBot (Fin L)) m.1.1 (↑i.1 : WithBot (Fin L)) = 0 :=
    Finsupp.single_eq_of_ne WithBot.coe_ne_bot
  have hEven :
      m.2.1.embDomain
          (⟨fun i => (i.1 : WithBot (Fin L)), fun _ _ h =>
            Subtype.ext (WithBot.coe_injective h)⟩ :
            {i : Fin L // Even (e i)} ↪ WithBot (Fin L)) (↑i.1 : WithBot (Fin L)) = 0 := by
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨a, ha⟩
    have hval : a.1 = i.1 := WithBot.coe_injective ha
    exact (Nat.not_even_iff_odd.mpr i.2) (hval ▸ a.2)
  have hOdd : ∑ k ∈ m.2.2,
      Finsupp.single (↑k.1 : WithBot (Fin L)) (1 : ℕ) (↑i.1 : WithBot (Fin L)) =
      if i ∈ m.2.2 then 1 else 0 := by
    by_cases hi : i ∈ m.2.2
    · rw [ite_eq_left hi]
      rw [Finset.sum_eq_single i]
      · exact Finsupp.single_eq_same
      · intro k _ hki
        apply Finsupp.single_eq_of_ne
        intro heq
        exact hki (Subtype.ext (WithBot.coe_injective heq).symm)
      · intro hnot
        exact absurd hi hnot
    · rw [ite_eq_right hi]
      apply Finset.sum_eq_zero
      intro k hk
      apply Finsupp.single_eq_of_ne
      intro heq
      have hki : i = k := Subtype.ext (WithBot.coe_injective heq)
      exact hi (hki ▸ hk)
  rw [hBot, hEven, hOdd]
  simp

/-- Raising the `z` power by one and subtracting the monomial `z` gives the signed
bulk exponent of the original label. -/
theorem zBulkSignedExponent_pred_bot {M : Type*} {L : ℕ} (e : Fin L → ℕ)
    (m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)}))
    (k : ℕ) :
    zBulkSignedExponent e (((k + 1, m.1.2), m.2)) -
        Finsupp.single (⊥ : WithBot (Fin L)) 1 =
      zBulkSignedExponent e (((k, m.1.2), m.2)) := by
  classical
  apply Finsupp.ext
  intro i
  rw [Finsupp.tsub_apply]
  cases i with
  | bot =>
    rw [zBulkSignedExponent_bot, zBulkSignedExponent_bot, Finsupp.single_eq_same]
    dsimp
  | coe j =>
    rw [Finsupp.single_eq_of_ne (WithBot.coe_ne_bot (a := j)), Nat.sub_zero]
    by_cases hj : Even (e j)
    · rw [zBulkSignedExponent_even e (((k + 1, m.1.2), m.2)) ⟨j, hj⟩,
        zBulkSignedExponent_even e (((k, m.1.2), m.2)) ⟨j, hj⟩]
    · have ho : Odd (e j) := Nat.not_even_iff_odd.mp hj
      rw [zBulkSignedExponent_odd_apply e (((k + 1, m.1.2), m.2)) ⟨j, ho⟩,
        zBulkSignedExponent_odd_apply e (((k, m.1.2), m.2)) ⟨j, ho⟩]

end HodgeAtoms
