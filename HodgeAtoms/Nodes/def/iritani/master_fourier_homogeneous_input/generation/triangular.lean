module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Order.WellFounded

public section

namespace HodgeAtoms

/-- A triangular additive system with solvable leading equations is solvable. The unknowns are
families `u`, the value at `j` depends only on the entries `u i` with `i` equal to or below `j`, and
the leading equation at `j` is solved by families vanishing below `j`. -/
theorem exists_solution_of_wellFounded_triangular {I : Type*} {r : I → I → Prop} (hr : WellFounded r)
    {U : I → Type*} [∀ i, AddCommGroup (U i)] {W : Type*} [AddCommGroup W] (V : I → AddSubgroup W)
    (F : (∀ i, U i) →+ (I → W)) (hV : ∀ u j, F u j ∈ V j)
    (htri : ∀ u j, (∀ i, r i j → u i = 0) → u j = 0 → F u j = 0)
    (hlead : ∀ j, ∀ v ∈ V j, ∃ u : ∀ i, U i, (∀ i, r i j → u i = 0) ∧ F u j = v)
    (v : I → W) (hv : ∀ j, v j ∈ V j) : ∃ u, F u = v := by
  classical
  -- the family below `j`, extended by zero
  let cut (j : I) (u : ∀ i, r i j → U i) : ∀ i, U i := fun i => if h : r i j then u i h else 0
  have hsol (j : I) (u : ∀ i, r i j → U i) :
      ∃ x : ∀ i, U i, (∀ i, r i j → x i = 0) ∧ F x j = v j - F (cut j u) j :=
    hlead j _ ((V j).sub_mem (hv j) (hV _ j))
  choose x hx0 hx using hsol
  let u : ∀ j, U j := hr.fix fun j rec => x j rec j
  have hu (j : I) : u j = x j (fun i _ => u i) j := hr.fix_eq _ j
  refine ⟨u, funext fun j => ?_⟩
  have hirr : ¬ r j j := hr.induction (C := fun j => ¬ r j j) j fun j ih h => ih j h h
  have hdiff := htri (u - (cut j (fun i _ => u i) + x j fun i _ => u i)) j
    (fun i hi => by
      have hc : cut j (fun i _ => u i) i = u i := dif_pos hi
      rw [Pi.sub_apply, Pi.add_apply, hc, hx0 j _ i hi, add_zero, sub_self])
    (by
      have hc : cut j (fun i _ => u i) j = 0 := dif_neg hirr
      rw [Pi.sub_apply, Pi.add_apply, hc, zero_add, ← hu j, sub_self])
  rw [map_sub, map_add, Pi.sub_apply, Pi.add_apply, hx, sub_eq_zero] at hdiff
  exact hdiff.trans (add_sub_cancel _ _)

end HodgeAtoms
