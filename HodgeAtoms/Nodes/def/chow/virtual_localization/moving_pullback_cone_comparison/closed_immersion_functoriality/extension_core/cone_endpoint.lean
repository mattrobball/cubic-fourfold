module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Category
public section
open CategoryTheory
namespace HodgeAtoms.Stack
/-- Changing the chain representatives at both ends preserves a face comparison. -/
theorem coneSpecialization_endpoint
    {B C D E : Type*} [Category* B] [Category* C] [Category* D] [Category* E]
    {L : B ⥤ C} {M : C ⥤ E} {R : B ⥤ D} {N : D ⥤ E}
    (τ : L ⋙ M ≅ R ⋙ N)
    {X Y : B} {X' Y' : C} {U V : D} {U' V' : E}
    (x : X ≅ Y) (y : X' ≅ Y') (i : R.obj X ≅ U) (j : M.obj X' ≅ U')
    (a : R.obj Y ⟶ V) (b : M.obj Y' ⟶ V') (m : L.obj Y ⟶ Y') (u : N.obj V ⟶ V')
    (h : τ.hom.app Y ≫ N.map a ≫ u = M.map m ≫ b) :
    τ.hom.app X ≫ N.map (i.hom ≫ (i.inv ≫ R.map x.hom ≫ a)) ≫ u =
      M.map (L.map x.hom ≫ m ≫ y.inv) ≫ j.hom ≫ (j.inv ≫ M.map y.hom ≫ b) := by
  have hn : M.map (L.map x.hom) ≫ τ.hom.app Y = τ.hom.app X ≫ N.map (R.map x.hom) :=
    τ.hom.naturality _
  rw [Iso.hom_inv_id_assoc,Iso.hom_inv_id_assoc,N.map_comp,Category.assoc,← Category.assoc,
    ← hn,Category.assoc,h,M.map_comp,M.map_comp m,Category.assoc,Category.assoc,
    ← Category.assoc (M.map y.inv),← M.map_comp y.inv,Iso.inv_hom_id,M.map_id,Category.id_comp]
end HodgeAtoms.Stack
