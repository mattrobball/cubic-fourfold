module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Category

public section
open CategoryTheory
namespace HodgeAtoms

/-- Centrality moves the character actions through the two face comparisons. -/
theorem actionCharacterFaceLaws
    {C D : Type*} [Category* C] [Category* D]
    (Q M B : C ⥤ D) {U V : C} (v : V ⟶ U)
    (m : Q.obj U ≅ M.obj U) (w : Q.obj V ≅ B.obj U)
    (c : 𝟭 C ≅ 𝟭 C) (z y : 𝟭 D ≅ 𝟭 D)
    (hb : B.map (c.hom.app U) = z.hom.app (B.obj U))
    (hq : Q.map (c.hom.app U) = y.hom.app (Q.obj U))
    (hm : M.map (c.hom.app U) = z.hom.app (M.obj U) ≫ y.hom.app (M.obj U)) :
    m.hom ≫ M.map (c.hom.app U) ≫ m.inv =
        Q.map (c.hom.app U) ≫ z.hom.app (Q.obj U) ∧
    w.hom ≫ B.map (c.hom.app U) ≫ w.inv ≫ Q.map v =
        Q.map v ≫ z.hom.app (Q.obj U) := by
  have hn {X Y : D} (f : X ⟶ Y) (t : 𝟭 D ≅ 𝟭 D) :
      f ≫ t.hom.app Y = t.hom.app X ≫ f := t.hom.naturality f
  constructor
  · rw [hm, hq, Category.assoc, ← Category.assoc, hn m.hom z,
      Category.assoc, ← Category.assoc m.hom, hn m.hom y,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hn _ y
  · rw [hb, ← Category.assoc, hn w.hom z, Category.assoc, Iso.hom_inv_id_assoc]
    exact (hn _ z).symm

end HodgeAtoms
