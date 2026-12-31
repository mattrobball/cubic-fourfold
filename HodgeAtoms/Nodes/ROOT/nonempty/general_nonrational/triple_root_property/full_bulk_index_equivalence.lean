module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Option.Basic
public import Mathlib.Logic.Equiv.Defs

public section

namespace HodgeAtoms

/-- Splitting off the middle range of divisor indices from an ordered bulk basis
retains every coordinate exactly once, including the unit at zero. -/
@[blueprint "full_bulk_index_equivalence"]
theorem exists_fullBulkIndexEquivalence (s m : ℕ) (hms : m ≤ s) :
    ∃ e : (Option {i : Fin (s + 1) // m < i.val} ⊕ Fin m) ≃ Fin (s + 1),
      ∀ u, e u = Sum.elim (Option.elim' 0 Subtype.val)
        (fun j : Fin m => (⟨j.val + 1, by omega⟩ : Fin (s + 1))) u := by
  let out : (Option {i : Fin (s + 1) // m < i.val} ⊕ Fin m) → Fin (s + 1) :=
    Sum.elim (Option.elim' 0 Subtype.val) (fun j => ⟨j.val + 1, by omega⟩)
  let into (i : Fin (s + 1)) : Option {i : Fin (s + 1) // m < i.val} ⊕ Fin m :=
    if hzero : i.val = 0 then .inl none
    else if hhigh : m < i.val then .inl (some ⟨i, hhigh⟩)
    else .inr ⟨i.val - 1, by omega⟩
  refine ⟨⟨out, into, ?_, ?_⟩, fun _ => rfl⟩
  · rintro (u | j)
    · cases u with
      | none =>
        dsimp only [out, into, Sum.elim_inl, Option.elim']
        have h0 : (0 : Fin (s + 1)).val = 0 := rfl
        rw [dite_eq_left h0]
      | some i =>
        have hpos : i.val.val ≠ 0 := by
          have := i.property
          omega
        dsimp only [out, into, Sum.elim_inl, Option.elim']
        rw [dite_eq_right hpos, dite_eq_left i.property]
    · have hpos : (⟨j.val + 1, by omega⟩ : Fin (s + 1)).val ≠ 0 := by
        dsimp only
        omega
      have hsmall : ¬ m < (⟨j.val + 1, by omega⟩ : Fin (s + 1)).val := by
        dsimp only
        omega
      dsimp only [out, into, Sum.elim_inr]
      rw [dite_eq_right hpos, dite_eq_right hsmall]
      rfl
  · intro i
    by_cases hzero : i.val = 0
    · dsimp only [into, out]
      rw [dite_eq_left hzero]
      exact (Fin.ext hzero).symm
    · by_cases hhigh : m < i.val
      · dsimp only [into, out]
        rw [dite_eq_right hzero, dite_eq_left hhigh]
        rfl
      · dsimp only [into, out]
        rw [dite_eq_right hzero, dite_eq_right hhigh]
        apply Fin.ext
        dsimp only [Sum.elim_inr]
        omega

end HodgeAtoms
