module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Whiskering

public section

namespace HodgeAtoms.Stack

open CategoryTheory

/-- Componentwise naturality of a comparison to three iterated pullbacks. -/
theorem iteratedPullbackComparison_natural
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {L L' : A ⥤ D} {P : A ⥤ C} {F : A ⥤ B} {G : B ⥤ C} (H : C ⥤ D)
    (e : L ⟶ L') (d : L' ⟶ P ⋙ H) (c : P ⟶ F ⋙ G) {X Y : A} (v : X ⟶ Y) :
    L.map v ≫ (e.app Y ≫ d.app Y ≫ H.map (c.app Y)) =
      (e.app X ≫ d.app X ≫ H.map (c.app X)) ≫ H.map (G.map (F.map v)) :=
  (e ≫ d ≫ Functor.whiskerRight c H).naturality v

end HodgeAtoms.Stack
