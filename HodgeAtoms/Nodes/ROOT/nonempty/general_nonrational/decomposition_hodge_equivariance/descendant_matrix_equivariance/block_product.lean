module

public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace HodgeAtoms

/-- Grouping a list by the image of each letter distributes over ordered
multiplication. The coefficient ring may be noncommutative. -/
theorem finsum_list_map_fiber_prod
    {A B R : Type*} [Semiring R] (π : A → B)
    (hπ : ∀ b : B, Finite {a // π a = b}) (f : A → R) (bs : List B) :
    Finite {xs : List A // xs.map π = bs} ∧
      (∑ᶠ xs : {xs : List A // xs.map π = bs}, (xs.val.map f).prod) =
        (bs.map (fun b => ∑ᶠ a : {a // π a = b}, f a.val)).prod := by
  classical
  induction bs with
  | nil =>
      let u : {xs : List A // xs.map π = []} := ⟨[], rfl⟩
      have he (v : {xs : List A // xs.map π = []}) : v = u := by
        exact Subtype.ext (List.map_eq_nil_iff.mp v.property)
      have : Unique {xs : List A // xs.map π = []} := ⟨⟨u⟩, he⟩
      refine ⟨inferInstance, ?_⟩
      rw [finsum_eq_single _ u (fun v h => (h (he v)).elim)]
      rfl
  | cons b bs ih =>
      let F := {a // π a = b}
      let T := {xs : List A // xs.map π = bs}
      let U := {xs : List A // xs.map π = b :: bs}
      let join : F × T → U := fun x =>
        ⟨x.1.val :: x.2.val, by rw [List.map_cons, x.1.property, x.2.property]⟩
      have hj : Function.Bijective join := by
        constructor
        · intro x y h
          have hc := List.cons.inj (congrArg Subtype.val h)
          exact Prod.ext (Subtype.ext hc.1) (Subtype.ext hc.2)
        · rintro ⟨xs, hxs⟩
          obtain ⟨a, ys, rfl, ha, hy⟩ := List.map_eq_cons_iff.mp hxs
          exact ⟨(⟨a, ha⟩, ⟨ys, hy⟩), rfl⟩
      let e := Equiv.ofBijective join hj
      let : Finite F := hπ b
      let : Finite T := ih.1
      let : Finite U := Finite.of_surjective join hj.2
      let : Fintype F := Fintype.ofFinite _
      let : Fintype T := Fintype.ofFinite _
      let : Fintype U := Fintype.ofFinite _
      refine ⟨inferInstance, ?_⟩
      rw [List.map_cons, List.prod_cons, ← ih.2, finsum_eq_sum_of_fintype,
        finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← e.sum_comp, Fintype.sum_prod_type,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun xs _ => by
        change ((a.val :: xs.val).map f).prod = _
        rw [List.map_cons, List.prod_cons]

end HodgeAtoms
