module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slot_step
public import Mathlib.Logic.Embedding.Basic

public section
namespace HodgeAtoms

/-- While peeling the matching tower, replace exactly the next occupied
slot by a dual. Earlier duals, later arms and free slots all pull from
the tail. The slot embedding need not preserve order. -/
theorem bigJFixed_slot_word {H D R : Type} [Ring H] [Ring D] [Ring R]
    {I V : Type*} [Fintype I] [AddCommMonoid V] {s n : ℕ}
    (u : Fin n ↪ Fin s) (v : List I) (l : Fin n) (hl : l.val = v.length)
    (F : R →+* H) (G : R →+* D)
    (freeH : Fin s → H) (freeD : Fin s → D)
    (armH : Fin n → H) (armD : Fin n → D)
    (dualH : Fin n → I → H) (dualD : Fin n → I → D)
    (ev : H → V) (tail : I → D → V)
    (hf : ∀ j, j ∉ Set.range u → ∃ z, freeH j = F z ∧ freeD j = G z)
    (ha : ∀ j, l < j → ∃ z, armH j = F z ∧ armD j = G z)
    (hd : ∀ j, j < l → ∀ i, ∃ z, dualH j i = F z ∧ dualD j i = G z)
    (diag : ∀ p q, ev (F p * armH l * F q) =
      ∑ i, tail i (G p * dualD l i * G q)) :
    let w := Function.extend u (fun j => v[j.val]?.elim (armH j) (dualH j)) freeH
    let t := fun i => Function.extend u
      (fun j => (v ++ [i])[j.val]?.elim (armD j) (dualD j)) freeD
    ev (List.ofFn w).prod = ∑ i, tail i (List.ofFn (t i)).prod := by
  intro w t
  refine bigJFixed_slot_step (u l) F G w t _ _ ev tail ?_ ?_ ?_ diag
  · simp [w, u.injective.extend_apply, hl]
  · intro i
    simp [t, u.injective.extend_apply, hl]
  · intro a hne
    by_cases h : a ∈ Set.range u
    · obtain ⟨j,rfl⟩ := h
      have nej : j ≠ l := fun eq => hne (congrArg u eq)
      rcases lt_or_gt_of_ne nej with hj | hj
      · have hlt : j.val < v.length := hl ▸ hj
        obtain ⟨z,h₁,h₂⟩ := hd j hj v[j.val]
        refine ⟨z,?_,fun i => ?_⟩
        · simpa only [w,u.injective.extend_apply,List.getElem?_eq_getElem hlt,Option.elim_some]
            using h₁
        · simp only [t,u.injective.extend_apply,List.getElem?_append_left hlt,
            List.getElem?_eq_getElem hlt,Option.elim_some,h₂]
      · have hgt : v.length < j.val := hl ▸ hj
        obtain ⟨z,h₁,h₂⟩ := ha j hj
        refine ⟨z,?_,fun i => ?_⟩
        · simp only [w,u.injective.extend_apply,List.getElem?_eq_none hgt.le,Option.elim_none,h₁]
        · have hn : (v ++ [i]).length ≤ j.val := by simpa using Nat.succ_le_of_lt hgt
          simp only [t,u.injective.extend_apply,List.getElem?_eq_none hn,Option.elim_none,h₂]
    · obtain ⟨z,h₁,h₂⟩ := hf a h
      exact ⟨z,(Function.extend_apply' _ _ _ h).trans h₁,
        fun _ => (Function.extend_apply' _ _ _ h).trans h₂⟩

end HodgeAtoms
