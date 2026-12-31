module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Perfect.Approximation.OpenSubscheme

public noncomputable section
open CategoryTheory
namespace HodgeAtoms.Stack.CotangentLocal
open Opposite

/-- Paste a transposed evaluation square with the restriction square for the
derived dual, cancelling the comparison of the two composite pullbacks. -/
theorem chartDualPaste {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (W : A ⥤ B) (L : C ⥤ B) (D : Bᵒᵖ ⥤ B)
    {P U X : A} {Q Y Z R : B} {H I J : C}
    (u : Q ⟶ W.obj P) (f : P ⟶ U) (g : Q ⟶ D.obj (op (L.obj J)))
    (α : X ≅ U) (β : Y ≅ D.obj (op (L.obj J)))
    (c : W.obj X ≅ Y) (δ : W.obj U ≅ D.obj (op (L.obj I)))
    (d : I ≅ J) (a : H ≅ I) (b : Z ≅ L.obj H)
    (m : W.obj U ⟶ R) (n : R ⟶ D.obj (op Z))
    (hα : c.inv ≫ W.map α.hom ≫ δ.hom =
      β.hom ≫ (L.op ⋙ D).map d.hom.op)
    (hδ : δ.hom = m ≫ n ≫ D.map b.inv.op ≫ (L.op ⋙ D).map a.inv.op)
    (ht : u ≫ W.map f ≫ m ≫ n = g ≫ D.map (b.hom ≫ L.map (a.hom ≫ d.hom)).op) :
    u ≫ W.map (f ≫ α.inv) ≫ c.hom = g ≫ β.inv := by
  apply (cancel_mono c.inv).mp
  apply (cancel_mono (W.map α.hom ≫ δ.hom)).mp
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [hα, Iso.inv_hom_id_assoc, ← Category.assoc (W.map α.inv), ← W.map_comp,
    Iso.inv_hom_id, W.map_id, Category.id_comp, hδ, reassoc_of% ht]
  simp only [Functor.comp_map, Functor.op_map, ← D.map_comp, ← op_comp, Iso.inv_hom_id_assoc,
    ← L.map_comp, Quiver.Hom.unop_op, Category.assoc]

end HodgeAtoms.Stack.CotangentLocal
