module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.EqToHom

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Translation at an initial object commutes with any compatible comparison. -/
theorem initialTranslation_comm_app {C D : Type*} [Category* C] [Category* D]
    {o : C} (ho : IsInitial o) (T A : C ⥤ C) (ha : IsInitial (A.obj o))
    (W : C ⥤ D) (t : W ⟶ T ⋙ W) (a : W ⟶ A ⋙ W)
    (ht : t.app o = W.map (ho.to (T.obj o)))
    (e : A.obj (T.obj o) = T.obj (A.obj o)) :
    (t.app o ≫ a.app (T.obj o)) ≫ eqToHom (congrArg W.obj e) =
      a.app o ≫ t.app (A.obj o) := by
  let b := ho.to (T.obj o)
  let c := (ho.uniqueUpToIso ha).hom
  have h : W.map (A.map b) ≫ eqToHom (congrArg W.obj e) = t.app (A.obj o) := by
    apply (cancel_epi (W.map c)).mp
    rw [t.naturality c, ht]
    change W.map c ≫ W.map (A.map b) ≫ eqToHom (congrArg W.obj e) =
      W.map b ≫ W.map (T.map c)
    rw [← eqToHom_map W e, ← W.map_comp, ← W.map_comp, ← W.map_comp]
    exact congrArg W.map (ho.hom_ext _ _)
  rw [ht, a.naturality, Category.assoc]
  exact congrArg (a.app o ≫ ·) h

end HodgeAtoms.Stack
