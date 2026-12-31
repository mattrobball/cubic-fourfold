module

public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public section
open CategoryTheory
namespace HodgeAtoms.Stack

/-- **From first maps to middle maps.** Let `H` be an additive functor commuting with the
shift, and let `e` and `Δ` intertwine a map `f` with a map `f'` after applying `H`. If the
middle maps are the negatives of the shifts of `f` and `f'`, and a map `j₀` followed by the
shift of `r` is the image of the first middle map, then `j₀` followed by the shift of
`r ≫ Δ` is the shift of `e` followed by the second middle map. -/
theorem bigJFixed_first_middle {C D : Type*} [Category C] [Category D] [Preadditive C]
    [Preadditive D] [HasShift C ℤ] [HasShift D ℤ] (H : C ⥤ D) [H.CommShift ℤ] [H.Additive]
    {T K : C} {T' K' N : D} (f : T ⟶ K) (f' : T' ⟶ K')
    {m : T⟦(1 : ℤ)⟧ ⟶ K⟦(1 : ℤ)⟧} {m' : T'⟦(1 : ℤ)⟧ ⟶ K'⟦(1 : ℤ)⟧}
    (hm : m = -f⟦(1 : ℤ)⟧') (hm' : m' = -f'⟦(1 : ℤ)⟧')
    (e : H.obj T ⟶ T') (Δ : H.obj K ⟶ K') (he : e ≫ f' = H.map f ≫ Δ)
    (j₀ : H.obj (T⟦(1 : ℤ)⟧) ⟶ N⟦(1 : ℤ)⟧) (r : N ⟶ H.obj K)
    (hj : j₀ ≫ r⟦(1 : ℤ)⟧' = H.map m ≫ (H.commShiftIso (1 : ℤ)).hom.app K) :
    j₀ ≫ (r ≫ Δ)⟦(1 : ℤ)⟧' = ((H.commShiftIso (1 : ℤ)).hom.app T ≫ e⟦(1 : ℤ)⟧') ≫ m' := by
  have n : H.map (f⟦(1 : ℤ)⟧') ≫ (H.commShiftIso (1 : ℤ)).hom.app K =
      (H.commShiftIso (1 : ℤ)).hom.app T ≫ (H.map f)⟦(1 : ℤ)⟧' :=
    (H.commShiftIso (1 : ℤ)).hom.naturality f
  subst hm hm'
  rw [Functor.map_comp, ← Category.assoc, hj, Functor.map_neg, Preadditive.neg_comp,
    Preadditive.neg_comp, n, Preadditive.comp_neg, Category.assoc, Category.assoc,
    ← Functor.map_comp, ← Functor.map_comp, he]

end HodgeAtoms.Stack
