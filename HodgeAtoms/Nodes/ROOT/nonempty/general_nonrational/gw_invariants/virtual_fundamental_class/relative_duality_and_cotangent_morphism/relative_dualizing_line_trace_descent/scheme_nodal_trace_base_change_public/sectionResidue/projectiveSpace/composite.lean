module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Basic

public section

open CategoryTheory

namespace HodgeAtoms

/-- A section comparison and a trace comparison give the comparison of their composite. -/
theorem projectiveResidue_composite {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {U A B T : C} {U' A' B' T' W : D}
    (u : U ⟶ A) (v : A ⟶ B) (r : B ⟶ T) (t : T ⟶ U)
    (u' : U' ⟶ A') (v' : A' ⟶ B') (r' : B' ⟶ T') (t' : T' ⟶ U')
    (e : F.obj U ⟶ U') (w : F.obj T ⟶ W) (z : W ⟶ T')
    (hs : F.map (u ≫ v ≫ r) ≫ w ≫ z = e ≫ u' ≫ v' ≫ r')
    (ht : w ≫ z ≫ t' = F.map t ≫ e) :
    F.map (u ≫ v ≫ r ≫ t) ≫ e = e ≫ u' ≫ v' ≫ r' ≫ t' := by
  have h := congrArg (fun m => m ≫ t') hs
  simp only [Category.assoc, ht, Functor.map_comp] at h ⊢
  exact h

end HodgeAtoms
