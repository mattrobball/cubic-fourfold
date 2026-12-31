module

public import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- Restriction commutes with changing both endpoints from direct pullbacks
to iterated pullbacks, even when the two test maps differ. -/
theorem pullHom_mapComp_coordinates {C : Type*} [Category* C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) {P A T R : C}
    (e : A ⟶ P) (M : F.obj ⟨op P⟩) (x y : T ⟶ A)
    (a : (F.map (x ≫ e).op.toLoc).toFunctor.obj M ⟶
      (F.map (y ≫ e).op.toLoc).toFunctor.obj M)
    (f : R ⟶ T) (x' y' : R ⟶ A) (hx : f ≫ x = x') (hy : f ≫ y = y') :
    pullHom (F := F) (f₁ := x) (f₂ := y)
      (M₁ := (F.map e.op.toLoc).toFunctor.obj M) (M₂ := (F.map e.op.toLoc).toFunctor.obj M)
      ((F.mapComp e.op.toLoc x.op.toLoc).inv.toNatTrans.app M ≫ a ≫
        (F.mapComp e.op.toLoc y.op.toLoc).hom.toNatTrans.app M) f x' y' hx hy =
      (F.mapComp e.op.toLoc x'.op.toLoc).inv.toNatTrans.app M ≫
        pullHom (F := F) (M₁ := M) (M₂ := M) (f₁ := x ≫ e) (f₂ := y ≫ e)
          a f (x' ≫ e) (y' ≫ e) (by rw [← hx, Category.assoc]) (by rw [← hy, Category.assoc]) ≫
        (F.mapComp e.op.toLoc y'.op.toLoc).hom.toNatTrans.app M := by
  have hxe : f ≫ x ≫ e = x' ≫ e := by rw [← hx, Category.assoc]
  have hye : f ≫ y ≫ e = y' ≫ e := by rw [← hy, Category.assoc]
  have L := Pseudofunctor.pullHom_mapComp'_inv (F := F) e M x (x ≫ e) rfl f x' (x' ≫ e) hx hxe
  have R' := Pseudofunctor.pullHom_mapComp'_hom (F := F) e M y (y ≫ e) rfl f y' (y' ≫ e) hy hye
  erw [F.mapComp'_eq_mapComp e.op.toLoc x.op.toLoc,
    F.mapComp'_eq_mapComp e.op.toLoc x'.op.toLoc] at L
  erw [F.mapComp'_eq_mapComp e.op.toLoc y.op.toLoc,
    F.mapComp'_eq_mapComp e.op.toLoc y'.op.toLoc] at R'
  let N := (F.map e.op.toLoc).toFunctor.obj M
  erw [Pseudofunctor.pullHom_comp (F := F) (M₁ := N) (M₂ := M) (M₃ := N)
    (f₁ := x) (f₂ := x ≫ e) (f₃ := y) _ _ f x' (x' ≫ e) y' hx hxe hy,
    Pseudofunctor.pullHom_comp (F := F) (M₁ := M) (M₂ := M) (M₃ := N)
      (f₁ := x ≫ e) (f₂ := y ≫ e) (f₃ := y) a _ f (x' ≫ e) (y' ≫ e) y' hxe hye hy,
    L, R']
  rfl

end HodgeAtoms.Stack
