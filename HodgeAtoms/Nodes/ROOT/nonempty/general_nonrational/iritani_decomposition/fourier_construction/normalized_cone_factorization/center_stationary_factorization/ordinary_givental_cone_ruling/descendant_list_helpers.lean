module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic

public section

namespace HodgeAtoms

/-- The number of odd inversions in a list: pairs of positions `p < q` whose entries are both
odd and decreasing. -/
@[blueprint "descendant_oddInv"]
def descendantOddInv {α : Type*} [LinearOrder α] (odd : α → Bool) (w : List α) : ℕ :=
  (w.tails.map fun tail =>
    match tail with
    | [] => 0
    | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i)) else 0).sum

/-- The entrywise product of a complex matrix along two lists of the same length, and `0` when
the lengths differ. -/
@[blueprint "descendant_listProdM"]
def descendantListProdM {A B : Type*} (M : A → B → ℂ) : List A → List B → ℂ
  | a :: as, b :: bs => M a b * descendantListProdM M as bs
  | [], [] => 1
  | _, _ => 0

end HodgeAtoms
