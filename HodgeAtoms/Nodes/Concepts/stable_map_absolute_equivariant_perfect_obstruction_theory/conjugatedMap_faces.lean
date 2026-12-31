module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso

public section

open CategoryTheory

namespace HodgeAtoms

/-- The two descent cocycles imply the face identity for a conjugated map. -/
theorem conjugatedMap_faces
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (P A : C ⥤ D) (Q M B : D ⥤ E)
    (m : P ⋙ Q ≅ P ⋙ M) (k : A ⋙ Q ≅ P ⋙ B) (z : A ⋙ B ≅ A ⋙ M)
    {X Y : C} (x : P.obj X ≅ A.obj X) (y : P.obj Y ≅ A.obj Y)
    (hx : M.mapIso x = (m.app X).symm ≪≫ Q.mapIso x ≪≫ k.app X ≪≫ B.mapIso x ≪≫ z.app X)
    (hy : M.mapIso y = (m.app Y).symm ≪≫ Q.mapIso y ≪≫ k.app Y ≪≫ B.mapIso y ≪≫ z.app Y)
    (f : X ⟶ Y) :
    let α := x.hom ≫ A.map f ≫ y.inv
    m.hom.app X ≫ M.map α ≫ m.inv.app Y =
      Q.map x.hom ≫ k.hom.app X ≫ B.map α ≫ k.inv.app Y ≫ Q.map y.inv := by
  intro α
  have hn : z.hom.app X ≫ M.map (A.map f) = B.map (A.map f) ≫ z.hom.app Y :=
    (z.hom.naturality f).symm
  have hx' := congrArg Iso.hom hx
  have hy' := congrArg Iso.inv hy
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, Functor.mapIso_inv] at hx' hy'
  simp only [α, Functor.map_comp, hx', hy', Category.assoc, Iso.hom_inv_id_app_assoc,
    Iso.hom_inv_id_app, Category.comp_id, reassoc_of% hn]

end HodgeAtoms
