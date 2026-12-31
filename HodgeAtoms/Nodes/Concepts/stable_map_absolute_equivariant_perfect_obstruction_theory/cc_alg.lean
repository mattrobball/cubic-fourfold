module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Homology.DerivedCategory.MateDerivedCategory
public noncomputable section
open CategoryTheory
namespace HodgeAtoms
local notation "ccShape" => ComplexShape.up ℤ

/-- Lift the comparison between two composites to the degreewise square. -/
theorem cochainFaceSquareComp {A B D : Type*} [Category* A] [Category* B] [Category* D]
    [Abelian A] [Abelian B] [Abelian D]
    {P L : A ⥤ B} {F G : B ⥤ D} {V W : A ⥤ D}
    [P.Additive] [L.Additive] [F.Additive] [G.Additive] [V.Additive] [W.Additive]
    (i : P ⋙ F ≅ V) (e : V ≅ W) (j : L ⋙ G ≅ W)
    (k : P ⋙ F ≅ L ⋙ G) (hk : k = i ≪≫ e ≪≫ j.symm) (C : CochainComplex A ℤ) :
    (Functor.mapHomologicalComplexCompIso i ccShape).inv.app C ≫
      (Stacks.CategoryTheory.TwoSquare.mapHomologicalComplex
        (TwoSquare.mk P L F G k.hom) ccShape).app C =
    (NatIso.mapHomologicalComplex e ccShape).hom.app C ≫
      (Functor.mapHomologicalComplexCompIso j ccShape).inv.app C := by
  subst k
  apply HomologicalComplex.hom_ext
  intro n
  change i.inv.app (C.X n) ≫ i.hom.app (C.X n) ≫ e.hom.app (C.X n) ≫ j.inv.app (C.X n) =
    e.hom.app (C.X n) ≫ j.inv.app (C.X n)
  rw [Iso.inv_hom_id_app_assoc]

/-- Cancel the two outer composition comparisons in the inverse cocycle. -/
theorem cochainFaceCancellation {D E : Type*} [Category* D] [Category* E]
    {A B C L F G V W X Y Z T : E ⥤ D}
    (a : A ≅ V) (b : B ≅ W) (c : C ≅ X) (d : L ≅ Y) (e : F ≅ Z) (f : G ≅ T)
    (M : E) (i : V.obj M ⟶ X.obj M) (j : Y.obj M ⟶ Z.obj M) (k : W.obj M ⟶ T.obj M)
    (u : A.obj M ⟶ B.obj M) (v : C.obj M ⟶ L.obj M) (w : F.obj M ⟶ G.obj M)
    (p : A.obj M ⟶ C.obj M) (q : L.obj M ⟶ F.obj M) (r : B.obj M ⟶ G.obj M)
    (hp : p = a.hom.app M ≫ i ≫ c.inv.app M)
    (hq : q = d.hom.app M ≫ j ≫ e.inv.app M)
    (hr : r = b.hom.app M ≫ k ≫ f.inv.app M)
    (h : a.inv.app M ≫ u ≫ b.hom.app M ≫ k =
      (i ≫ c.inv.app M ≫ v ≫ d.hom.app M) ≫ j ≫ e.inv.app M ≫ w ≫ f.hom.app M) :
    u ≫ r = p ≫ v ≫ q ≫ w := by
  rw [hp, hq, hr]
  apply (cancel_epi (a.inv.app M)).mp
  apply (cancel_mono (f.hom.app M)).mp
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id]
  simpa only [Category.assoc] using h

end HodgeAtoms
