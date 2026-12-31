module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Group.Submonoid.BigOperators

public section
namespace HodgeAtoms

/-- Finite ordered decompositions descend through a map with finite fibres on the cone. -/
theorem finite_lists_map_cone {G H : Type*} [AddCommMonoid G] [AddCommMonoid H]
    (C : AddSubmonoid G) (f : G →+ H)
    (hfin : ∀ x ∈ C, {xs : List G | (∀ y ∈ xs, y ∈ C ∧ y ≠ 0) ∧ xs.sum = x}.Finite)
    (hf : ∀ z, {x | x ∈ C ∧ f x = z}.Finite) (z : H) :
    {xs : List H | (∀ y ∈ xs, y ∈ C.map f ∧ y ≠ 0) ∧ xs.sum = z}.Finite := by
  have lift (ys : List H) (hy : ∀ y ∈ ys, y ∈ C.map f ∧ y ≠ 0) :
      ∃ xs : List G, (∀ x ∈ xs, x ∈ C ∧ x ≠ 0) ∧ xs.map f = ys := by
    induction ys with
    | nil => exact ⟨[], by simp⟩
    | cons y ys ih =>
      obtain ⟨hm, hn⟩ := hy y List.mem_cons_self
      obtain ⟨x, hx, rfl⟩ := AddSubmonoid.mem_map.mp hm
      obtain ⟨xs, hs, he⟩ := ih (fun b hb => hy b (List.mem_cons_of_mem _ hb))
      refine ⟨x :: xs, ?_, by rw [List.map_cons, he]⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact ⟨hx, fun e => hn (by rw [e, map_zero])⟩
      · exact hs b h
  have hall := (hf z).biUnion (fun x hx => hfin x hx.1)
  refine (hall.image (List.map f)).subset ?_
  intro ys hy
  obtain ⟨xs, hs, he⟩ := lift ys hy.1
  have hx : xs.sum ∈ {x | x ∈ C ∧ f x = z} :=
    ⟨C.list_sum_mem (fun b hb => (hs b hb).1), by rw [map_list_sum, he]; exact hy.2⟩
  exact ⟨xs, Set.mem_iUnion.mpr ⟨xs.sum, Set.mem_iUnion.mpr ⟨hx, hs, rfl⟩⟩, he⟩
end HodgeAtoms
