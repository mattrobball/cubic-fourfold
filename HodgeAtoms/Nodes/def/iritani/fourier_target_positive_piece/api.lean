module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
import all HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece

public section

namespace HodgeAtoms

/-- A coefficient family lies in the weight-`w` positive piece exactly when it vanishes off the
allowed exponents and the odd squares, has bounded pole order at each numerical degree and bulk
monomial, and every nonzero homogeneous coefficient has total weight `w`. -/
theorem mem_fourierTargetPositivePiece_iff {F L J : Type} [TopologicalSpace F]
    {allowed : L × ℤ → Prop} {weight : L × ℤ → ℤ} {bulk : J → ℤ} {w : ℤ}
    {v : (L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)} :
    v ∈ fourierTargetPositivePiece F L J allowed weight bulk w ↔
      (∀ l m, (¬ allowed l ∨ ∃ j, Odd (bulk j) ∧ 1 < m j) → v l m = 0) ∧
      (∀ l m, ∃ b : ℤ, ∀ k < b, v (l,k) m = 0) ∧
      ∀ l m k n, ((v l m).coeff k) n ≠ 0 →
        weight l + m.sum (fun j e => (e : ℤ) * bulk j) + 2 * (k : ℤ) + n = w := by
  let U : Submodule ℂ ((L × ℤ) → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing F ℂ)) :=
    { carrier := {v |
        (∀ l m, (¬ allowed l ∨ ∃ j, Odd (bulk j) ∧ 1 < m j) → v l m = 0) ∧
        (∀ l m, ∃ b : ℤ, ∀ k < b, v (l,k) m = 0) ∧
        ∀ l m k n, ((v l m).coeff k) n ≠ 0 →
          weight l + m.sum (fun j e => (e : ℤ) * bulk j) + 2 * (k : ℤ) + n = w}
      zero_mem' := by
        refine ⟨fun _ _ _ => rfl, fun _ _ => ⟨0, fun _ _ => rfl⟩, fun l m k n hne => ?_⟩
        exact absurd (by simp) hne
      add_mem' := by
        rintro u v ⟨hu, hu', hu''⟩ ⟨hv, hv', hv''⟩
        refine ⟨fun l m h => ?_, fun l m => ?_, fun l m k n hne => ?_⟩
        · rw [Pi.add_apply, Pi.add_apply, hu l m h, hv l m h, add_zero]
        · obtain ⟨b, hb⟩ := hu' l m
          obtain ⟨c, hc⟩ := hv' l m
          refine ⟨min b c, fun k hk => ?_⟩
          rw [Pi.add_apply, Pi.add_apply, hb k (lt_of_lt_of_le hk (min_le_left b c)),
            hc k (lt_of_lt_of_le hk (min_le_right b c)), add_zero]
        · by_cases h : ((u l m).coeff k) n = 0
          · refine hv'' l m k n fun h' => hne ?_
            rw [Pi.add_apply, Pi.add_apply, Polynomial.coeff_add, DirectSum.add_apply, h, h', add_zero]
          · exact hu'' l m k n h
      smul_mem' := by
        rintro c v ⟨hv, hv', hv''⟩
        refine ⟨fun l m h => ?_, fun l m => ?_, fun l m k n hne => ?_⟩
        · rw [Pi.smul_apply, Pi.smul_apply, hv l m h, smul_zero]
        · obtain ⟨b, hb⟩ := hv' l m
          exact ⟨b, fun k hk => by rw [Pi.smul_apply, Pi.smul_apply, hb k hk, smul_zero]⟩
        · refine hv'' l m k n fun h' => hne ?_
          rw [Pi.smul_apply, Pi.smul_apply, Polynomial.coeff_smul, DirectSum.smul_apply, h',
            smul_zero] }
  have hU : fourierTargetPositivePiece F L J allowed weight bulk w = U := Submodule.span_eq U
  rw [hU]
  exact Iff.rfl

end HodgeAtoms
