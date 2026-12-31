module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Finset.Sort

@[expose] public section

namespace HodgeAtoms

/-- The distinct values of an integer-valued function with finite range, listed in
increasing order. An empty domain is represented by one formal index with value `none`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.rank_cut_piece.rank_values"]
noncomputable def rankValues {α : Type*} (f : α → ℤ)
    (hfin : (Set.range f).Finite) : Σ m : ℕ, Fin m → Option ℤ := by
  classical
  let s : Finset ℤ := hfin.toFinset
  have hcard : s.card = Nat.card (Set.range f) := by
    rw [← Set.ncard_eq_toFinset_card (Set.range f) hfin, Set.ncard_def]
    rfl
  exact if h : Nonempty α then
    ⟨Nat.card (Set.range f), fun j => some (s.orderEmbOfFin hcard j)⟩
  else
    ⟨1, fun _ => none⟩

end HodgeAtoms
