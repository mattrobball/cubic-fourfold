module
public import Mathlib.CategoryTheory.Adjunction.Basic
public section
open CategoryTheory
namespace HodgeAtoms.Stack
variable {A B : Type*} [Category* A] [Category* B] {L : A ⥤ B} {R : B ⥤ A}

/-- Descend the ambient square of a comparison via the unit at the double. -/
theorem conormalAmbient_descend (adj : L ⊣ R) {P U K G : A} {Y K' G' : B}
    (r : U ⟶ R.obj Y) (c : R.obj Y ⟶ K) (c' : Y ⟶ K')
    (t : L.obj K ⟶ K') (s : L.obj G ⟶ G')
    (a : P ⟶ U) (a' : L.obj P ⟶ Y) (g : P ⟶ G)
    (i : G ⟶ K) (i' : G' ⟶ K')
    (hu : IsIso (adj.unit.app K)) (ht : IsIso t)
    (hc : adj.counit.app Y ≫ c' = L.map c ≫ t)
    (ha : a ≫ r = adj.homEquiv P Y a')
    (hi : L.map i ≫ t = s ≫ i')
    (hs : a' ≫ c' = L.map g ≫ s ≫ i') :
    a ≫ r ≫ c = g ≫ i := by
  have he : L.map (a ≫ r) ≫ adj.counit.app Y = a' := by
    rw [ha]
    exact (adj.homEquiv P Y).symm_apply_apply a'
  have h : L.map ((a ≫ r) ≫ c) = L.map (g ≫ i) := by
    apply (cancel_mono t).mp
    rw [L.map_comp (a ≫ r), Category.assoc, ← hc, ← Category.assoc, he, hs,
      L.map_comp g, Category.assoc, hi]
  rw [← Category.assoc]
  apply (cancel_mono (adj.unit.app K)).mp
  exact (adj.unit.naturality ((a ≫ r) ≫ c)).trans
    ((congrArg (fun f => adj.unit.app _ ≫ R.map f) h).trans (adj.unit.naturality (g ≫ i)).symm)

end HodgeAtoms.Stack
