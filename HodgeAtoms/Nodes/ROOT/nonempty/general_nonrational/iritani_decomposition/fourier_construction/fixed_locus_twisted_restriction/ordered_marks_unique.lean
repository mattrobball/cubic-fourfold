module
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public section
namespace HodgeAtoms

/-- The outlet, the free marks and the marks carried by arms determine the
same labelling in every family, including families with no arms. -/
theorem bigJFixed_ordered_marks_unique {n s m : ℕ} (u : Fin n ↪ Fin s) (σ : Fin m → Fin s) :
    let L := fun i => Finset.univ.filter fun a => σ a = i
    let k := fun j => (L (u j)).card
    let N := Fin.cons (α := fun _ : Fin (n+1) => ℕ) (s+1) (fun j => k j + 1)
    ∀ c c' : Fin (m+1) → Σ j, Fin (N j),
    c (Fin.last m) = c' (Fin.last m) →
    (∀ a : Fin m, σ a ∉ Set.range u → c a.castSucc = c' a.castSucc) →
    (∀ j (a : Fin (k j)), c ((L (u j)).orderEmbOfFin rfl a).castSucc =
      c' ((L (u j)).orderEmbOfFin rfl a).castSucc) →
    c = c' := by
  intro L k N c c' last free arm
  funext a
  induction a using Fin.lastCases with
  | last => exact last
  | cast a =>
    by_cases h : σ a ∈ Set.range u
    · obtain ⟨j,hj⟩ := h
      have ha : a ∈ Set.range ((L (u j)).orderEmbOfFin rfl) := by
        rw [(L (u j)).range_orderEmbOfFin rfl]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm⟩
      obtain ⟨b,rfl⟩ := ha
      exact arm j b
    · exact free a h

end HodgeAtoms
