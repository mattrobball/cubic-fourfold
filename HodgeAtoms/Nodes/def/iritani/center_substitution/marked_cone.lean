module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
public import Mathlib.Algebra.Group.Equiv.Defs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic

public section

namespace HodgeAtoms

/-- An effective class in a finite fibre over zero has rank zero, so for
a positive rank it is the zero class. -/
theorem effective_zero_of_finite_zero_fiber {G L : Type*}
    [AddCommMonoid G] [AddCommMonoid L] (A : AddSubmonoid G) (rk : G →+ ℤ)
    (hr : ∀ p ∈ A, p ≠ 0 → 0 < rk p) (push : G →+ L)
    (hfin : {x ∈ A | push x = 0}.Finite) (p : G) (hp : p ∈ A) (hz : push p = 0) : p = 0 := by
  by_contra hn
  obtain ⟨x, hx, hm⟩ := Set.exists_max_image {x ∈ A | push x = 0} rk hfin ⟨p, hp, hz⟩
  have hle := hm (x + p) ⟨A.add_mem hx.1 hp, by rw [map_add, hx.2, hz, add_zero]⟩
  rw [map_add] at hle
  exact (not_lt_of_ge hle) (lt_add_of_pos_right _ (hr p hp hn))

/-- Adjoining a nonnegative integer mark preserves finiteness of ordered
decompositions into nonzero parts, also after reordering the coordinates. -/
theorem finite_decompositions_marked {G M : Type*} [AddCommMonoid G] [AddCommMonoid M]
    (A : AddSubmonoid G)
    (hA : ∀ x ∈ A, {fs : List G | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (e : M ≃+ G × ℤ) (B : AddSubmonoid M)
    (hB : ∀ x, x ∈ B ↔ (e x).1 ∈ A ∧ 0 ≤ (e x).2) (x : M) (hx : x ∈ B) :
    {fs : List M | (∀ y ∈ fs, y ∈ B ∧ y ≠ 0) ∧ fs.sum = x}.Finite := by
  let N : AddSubmonoid ℤ :=
    { carrier := {n | 0 ≤ n}
      zero_mem' := show (0 : ℤ) ≤ 0 from le_rfl
      add_mem' := fun {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) => show 0 ≤ a + b from add_nonneg ha hb }
  have hN : ∀ n ∈ N, {fs : List ℤ | (∀ y ∈ fs, y ∈ N ∧ y ≠ 0) ∧ fs.sum = n}.Finite := by
    refine finite_decompositions N (AddMonoidHom.id ℤ)
      (fun _ hp hn => lt_of_le_of_ne hp (Ne.symm hn)) ?_
    intro n _
    refine (Set.finite_Icc 0 n).subset ?_
    rintro y ⟨hy, z, hz, rfl⟩
    exact ⟨hy, le_add_of_nonneg_right hz⟩
  have hf := finite_decompositions_prod A N hA hN (e x) ((hB x).mp hx)
  have hi : Function.Injective (List.map e) := List.map_injective_iff.mpr e.injective
  refine (hf.preimage hi.injOn).subset ?_
  rintro fs ⟨hs, he⟩
  refine ⟨?_, (map_list_sum e fs).symm.trans (congrArg e he)⟩
  intro y hy
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
  exact ⟨(hB p).mp (hs p hp).1, fun hz =>
    (hs p hp).2 (e.injective (hz.trans (map_zero e).symm))⟩

end HodgeAtoms
