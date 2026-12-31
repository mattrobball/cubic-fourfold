module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.finite_bulk_filtration_matching.completion_split_comparison.z_bulk_signed_exponent
import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

namespace HodgeAtoms

/-- The signed exponent detects the constant monomial in z and all bulk
variables. It imposes no condition on the curve label. -/
theorem zBulkSignedExponent_eq_zero_iff {M : Type*} {L : ℕ} (e : Fin L → ℕ)
    (m : (ℕ × M) × (({i : Fin L // Even (e i)} →₀ ℕ) × Finset {i : Fin L // Odd (e i)})) :
    zBulkSignedExponent e m = 0 ↔ m.1.1 = 0 ∧ m.2.1 = 0 ∧ m.2.2 = ∅ := by
  classical
  rw [zBulkSignedExponent_def]
  constructor
  · intro h
    have hp (i : WithBot (Fin L)) := DFunLike.congr_fun h i
    simp only [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.zero_apply,
      Nat.add_eq_zero_iff] at hp
    refine ⟨?_, ?_, ?_⟩
    · simpa only [Finsupp.single_eq_same] using (hp ⊥).1.1
    · ext j
      let ι : {i : Fin L // Even (e i)} ↪ WithBot (Fin L) :=
        ⟨fun i => (i.1 : WithBot (Fin L)), fun _ _ hij =>
          Subtype.ext (WithBot.coe_injective hij)⟩
      have hj : m.2.1.embDomain ι (ι j) = 0 := (hp (ι j)).1.2
      rw [Finsupp.embDomain_apply_self] at hj
      exact hj
    · apply Finset.eq_empty_of_forall_notMem
      intro j hj
      have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp
        (hp (↑j.1 : WithBot (Fin L))).2 j hj
      simp only [Finsupp.single_eq_same, one_ne_zero] at hz
  · rintro ⟨hz, he, ho⟩
    simp [hz, he, ho]

end HodgeAtoms
