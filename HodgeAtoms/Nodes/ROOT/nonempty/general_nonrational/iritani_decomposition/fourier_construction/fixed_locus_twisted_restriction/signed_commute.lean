module
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas
public import Mathlib.Algebra.Ring.Units
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Group.Commute.Units
public section
namespace HodgeAtoms

/-- The signed flag inverse and reversed descendant powers commute
with an ordered product whenever each marked factor does. -/
theorem bigJFixed_signed_commute {R I : Type*} [Ring R] {m : ℕ}
    (f : Fin (m+1) → R) (x : Rˣ) (hx : ↑x = f (Fin.last m))
    (t : ℕ) (k : Fin m → ℕ) (g : I → R) (l : List I)
    (h : ∀ i j, Commute (f i) (g j)) :
    Commute ((-1 : R) ^ (t+1) * (↑(x ^ (-(t : ℤ) - 1)) : R) *
      (List.ofFn fun i : Fin m => f i.castSucc ^ k i).reverse.prod) (l.map g).prod := by
  refine Commute.list_prod_right _ _ fun a ha => ?_
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  have hx' : Commute (x : R) (g j) := hx.symm ▸ h (Fin.last m) j
  refine Commute.mul_left (Commute.mul_left ((Commute.neg_one_left _).pow_left _)
    (hx'.units_zpow_left _)) ?_
  refine Commute.list_prod_left _ _ fun y hy => ?_
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hy)
  exact (h i.castSucc j).pow_left _
end HodgeAtoms
