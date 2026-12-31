module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic

public section
open CategoryTheory
namespace HodgeAtoms.Stack.CotangentLocal

/-- A square for conormal maps on the total sites descends through the adjunctions
when the unit at the target complex and its pullback comparison are invertible. -/
theorem descendConormalSquare {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] {U : A ⥤ B} {R : B ⥤ A} {V : C ⥤ D} {S : D ⥤ C}
    (a : U ⊣ R) (b : V ⊣ S) (F : A ⥤ C) (G : B ⥤ D) (e : F ⋙ V ≅ U ⋙ G)
    {X : B} {Y : D} {P : A} {Q : C} {P' : B} {Q' : D}
    (c : R.obj X ⟶ P) (d : S.obj Y ⟶ Q)
    (p : U.obj P ⟶ P') (q : V.obj Q ⟶ Q')
    (x : X ⟶ P') (y : Y ⟶ Q') (t : G.obj X ⟶ Y)
    (z : G.obj P' ⟶ Q') (k : F.obj P ⟶ Q)
    (hp : a.counit.app X ≫ x = U.map c ≫ p)
    (hq : b.counit.app Y ≫ y = V.map d ≫ q)
    (hz : G.map x ≫ z = t ≫ y)
    (hk : e.hom.app P ≫ G.map p ≫ z = V.map k ≫ q)
    (hu : IsIso (b.unit.app Q)) (hi : IsIso q) :
    F.map c ≫ k = b.homEquiv _ _ (e.hom.app (R.obj X) ≫ G.map (a.counit.app X) ≫ t) ≫ d := by
  apply (cancel_mono (b.unit.app Q)).mp
  erw [← b.unit_naturality, ← b.unit_naturality]
  refine congrArg (fun l => b.unit.app (F.obj (R.obj X)) ≫ S.map l) ?_
  apply (cancel_mono q).mp
  have he : V.map (F.map c) ≫ e.hom.app P = e.hom.app (R.obj X) ≫ G.map (U.map c) :=
    e.hom.naturality c
  have hm := (b.homEquiv _ _).symm_apply_apply
    (e.hom.app (R.obj X) ≫ G.map (a.counit.app X) ≫ t)
  rw [b.homEquiv_counit] at hm
  rw [V.map_comp, V.map_comp, Category.assoc, ← hk, ← Category.assoc, he,
    Category.assoc, ← Category.assoc (G.map _), ← G.map_comp, ← hp, G.map_comp,
    Category.assoc, hz, Category.assoc (V.map _), ← hq, ← Category.assoc (V.map _), hm]
  simp only [Category.assoc]

end HodgeAtoms.Stack.CotangentLocal
