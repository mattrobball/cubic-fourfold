module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ordinary_givental_cone_ruling.descendant_list_helpers
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.ordinary_givental_cone_ruling.descendant_list_helpers

public section

namespace HodgeAtoms

theorem descendantOddInv_nil {α : Type*} [LinearOrder α] (odd : α → Bool) :
    descendantOddInv odd [] = 0 := by
  rfl

theorem descendantOddInv_cons {α : Type*} [LinearOrder α] (odd : α → Bool) (a : α) (as : List α) :
    descendantOddInv odd (a :: as) =
      (if odd a then as.countP (fun j => odd j && decide (j < a)) else 0) +
        descendantOddInv odd as := by
  simp only [descendantOddInv, List.tails, List.map_cons, List.sum_cons]

theorem descendantOddInv_def {α : Type*} [LinearOrder α] (odd : α → Bool) (w : List α) :
    descendantOddInv odd w =
      (w.tails.map fun tail =>
        match tail with
        | [] => 0
        | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i)) else 0).sum := by
  rfl

theorem descendantListProdM_nil_nil {A B : Type*} (M : A → B → ℂ) :
    descendantListProdM M [] [] = 1 := by
  rfl

theorem descendantListProdM_cons_cons {A B : Type*} (M : A → B → ℂ) (a : A) (as : List A)
    (b : B) (bs : List B) :
    descendantListProdM M (a :: as) (b :: bs) = M a b * descendantListProdM M as bs := by
  rfl

theorem descendantListProdM_nil_cons {A B : Type*} (M : A → B → ℂ) (b : B) (bs : List B) :
    descendantListProdM M [] (b :: bs) = 0 := by
  rfl

theorem descendantListProdM_cons_nil {A B : Type*} (M : A → B → ℂ) (a : A) (as : List A) :
    descendantListProdM M (a :: as) [] = 0 := by
  rfl

end HodgeAtoms
