module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api

public section

namespace HodgeAtoms

/-- The levels of the chamber filtration on a homogeneous positive piece. Let `C` be a submonoid of
`L` and `s`, `q` two of its elements, such that every element of `C` has only finitely many
subtractions of `s` and `q` in `C`. The `k`-th level consists of the families supported on exponents
from which some `i s + j q` with `k ≤ i + j` can be subtracted inside `C`. The levels are
decreasing, separated and complete. -/
@[blueprint "fourier_chamber_levels_complete"]
theorem fourierChamberLevels_complete {F L J : Type} [TopologicalSpace F] [AddCommGroup L]
    (C : AddSubmonoid L) (s q : L) (hs : s ∈ C) (hq : q ∈ C)
    (hC : ∀ l ∈ C, ∃ k : ℕ, ∀ i j : ℕ, k ≤ i + j → l - (i • s + j • q) ∉ C)
    (weight : L → ℤ) (θ : J → ℤ) (w : ℤ) :
    ∃ E : ℕ → Submodule ℂ (fourierTargetPositivePiece F L J (fun l => l.1 ∈ C ∧ l.2 = 0)
        (fun l => weight l.1) θ w),
      (∀ k v, v ∈ E k ↔ ∀ (l : L × ℤ) (m : J →₀ ℕ),
        (∀ i j : ℕ, k ≤ i + j → l.1 - (i • s + j • q) ∉ C) → v.val l m = 0) ∧
      Antitone E ∧ (∀ v, (∀ k, v ∈ E k) → v = 0) ∧
      ∀ x : ℕ → fourierTargetPositivePiece F L J (fun l => l.1 ∈ C ∧ l.2 = 0)
          (fun l => weight l.1) θ w,
        (∀ n, x (n + 1) - x n ∈ E n) →
          ∃ y : fourierTargetPositivePiece F L J (fun l => l.1 ∈ C ∧ l.2 = 0)
            (fun l => weight l.1) θ w, ∀ n, y - x n ∈ E n := by
  have hC' : ∀ l : L, ∃ k : ℕ, ∀ i j : ℕ, k ≤ i + j → l - (i • s + j • q) ∉ C := by
    intro l
    by_cases hl : l ∈ C
    · exact hC l hl
    · refine ⟨0, fun i j _ hmem => hl ?_⟩
      have hmem2 : i • s + j • q ∈ C := add_mem (C.nsmul_mem hs i) (C.nsmul_mem hq j)
      have h2 : (l - (i • s + j • q)) + (i • s + j • q) ∈ C := add_mem hmem hmem2
      rwa [sub_add_cancel] at h2
  let E : ℕ → Submodule ℂ (fourierTargetPositivePiece F L J (fun l => l.1 ∈ C ∧ l.2 = 0)
      (fun l => weight l.1) θ w) := fun k =>
    { carrier := {v | ∀ (l : L × ℤ) (m : J →₀ ℕ),
          (∀ i j : ℕ, k ≤ i + j → l.1 - (i • s + j • q) ∉ C) → v.val l m = 0}
      zero_mem' := by
        intro l m _
        simp
      add_mem' := by
        intro a b ha hb l m hm
        simp [ha l m hm, hb l m hm]
      smul_mem' := by
        intro c a ha l m hm
        simp [ha l m hm] }
  have hEmem : ∀ k v, v ∈ E k ↔ ∀ (l : L × ℤ) (m : J →₀ ℕ),
      (∀ i j : ℕ, k ≤ i + j → l.1 - (i • s + j • q) ∉ C) → v.val l m = 0 :=
    fun k v => Iff.rfl
  refine ⟨E, hEmem, ?_, ?_, ?_⟩
  · intro a b hab v hv
    rw [hEmem] at hv ⊢
    intro l m hm
    exact hv l m fun i j hij => hm i j (le_trans hab hij)
  · intro v hv
    apply Subtype.ext
    funext l m
    show v.val l m = 0
    obtain ⟨k, hk⟩ := hC' l.1
    exact (hEmem k v).mp (hv k) l m hk
  · intro x hx
    have hex : ∀ l : L × ℤ, ∃ k : ℕ, ∀ i j : ℕ, k ≤ i + j → l.1 - (i • s + j • q) ∉ C :=
      fun l => hC' l.1
    choose nl hnl using hex
    have hstab : ∀ (l : L × ℤ) (m : J →₀ ℕ) {a b : ℕ},
        (∀ i j : ℕ, a ≤ i + j → l.1 - (i • s + j • q) ∉ C) → a ≤ b →
        (x b).val l m = (x a).val l m := by
      intro l m a b ha hab
      induction b, hab using Nat.le_induction with
      | base => rfl
      | succ k hak ih =>
        have hdiff : ((x (k + 1) - x k).val) l m = 0 :=
          (hEmem k _).mp (hx k) l m fun i j hij => ha i j (le_trans hak hij)
        have hsub : (x (k + 1)).val l m - (x k).val l m = 0 := by simpa using hdiff
        exact (sub_eq_zero.mp hsub).trans ih
    refine ⟨⟨fun l m => (x (nl l)).val l m, ?_⟩, ?_⟩
    · rw [mem_fourierTargetPositivePiece_iff]
      refine ⟨fun l m h => ?_, fun l m => ?_, fun l m kk nn hne => ?_⟩
      · show (x (nl l)).val l m = 0
        exact (mem_fourierTargetPositivePiece_iff.mp (x (nl l)).property).1 l m h
      · refine ⟨0, fun kk hkk => ?_⟩
        show (x (nl (l, kk))).val (l, kk) m = 0
        apply (mem_fourierTargetPositivePiece_iff.mp (x (nl (l, kk))).property).1
        refine Or.inl ?_
        intro hallowed
        exact (ne_of_lt hkk) hallowed.2
      · exact (mem_fourierTargetPositivePiece_iff.mp (x (nl l)).property).2.2 l m kk nn hne
    · intro n
      rw [hEmem]
      intro l m hm
      have hEq : (x n).val l m = (x (nl l)).val l m := by
        rcases le_total (nl l) n with hle | hle
        · exact hstab l m (hnl l) hle
        · exact (hstab l m hm hle).symm
      show (x (nl l)).val l m - (x n).val l m = 0
      exact sub_eq_zero.mpr hEq.symm

end HodgeAtoms
