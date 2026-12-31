module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso

public section

namespace HodgeAtoms.Stack
open CategoryTheory

/-- Pasting the chart transfer with the inverse base comparison and the change of ideal. -/
theorem traceKernel_difference_paste
    {C D V : Type*} [Category* C] [Category* D] [Category* V]
    (S : C ⥤ D) {X Y Z W H : C} (m : X ⟶ Y) (w : Y ⟶ Z) (n : Z ⟶ W) (d : W ⟶ H)
    {A B E F G I L O : D} (a : A ⟶ B) (b : B ⟶ S.obj X)
    (i : B ⟶ E) (j : E ⟶ F) (k : F ⟶ G) (l : G ⟶ I)
    {P Q : V} {T U : V ⥤ D} (e : I ⟶ U.obj P)
    (u : T.obj P ≅ L) (v : T ≅ U) (x : P ⟶ Q)
    (r : U.obj Q ≅ O) (g : T.obj Q ⟶ S.obj W)
    (h : b ≫ S.map (m ≫ w ≫ n) =
      i ≫ j ≫ k ≫ l ≫ e ≫ U.map x ≫ r.hom ≫ ((v.app Q) ≪≫ r).inv ≫ g) :
    (a ≫ i ≫ j ≫ k ≫ l ≫ e ≫ v.inv.app P ≫ u.hom) ≫ u.inv ≫ T.map x ≫ g ≫ S.map d =
    (a ≫ b) ≫ S.map (m ≫ w ≫ n ≫ d) := by
  rw [← Category.assoc w, ← Category.assoc m (w ≫ n), S.map_comp (m ≫ w ≫ n) d, Category.assoc a b,
    ← Category.assoc b, h]
  simp only [Iso.trans_inv, Iso.app_inv, Category.assoc, Iso.hom_inv_id_assoc,
    NatTrans.naturality_assoc]

end HodgeAtoms.Stack
