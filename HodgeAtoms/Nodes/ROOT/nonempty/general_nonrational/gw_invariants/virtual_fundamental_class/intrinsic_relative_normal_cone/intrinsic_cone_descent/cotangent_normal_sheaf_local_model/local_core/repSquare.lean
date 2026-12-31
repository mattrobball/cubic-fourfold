module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Perfect.Approximation.OpenSubscheme

public noncomputable section
open CategoryTheory
namespace HodgeAtoms.Stack.CotangentLocal

/-- A square over a global object passes to the chosen representatives of its
two restrictions, using compatibility of the comparison with localization. -/
theorem goodTruncation_repSquare
    {A B E : Type*} [Category* A] [Category* B] [Category* E]
    {F : A ⥤ B} (W : B ⥤ E) {H : A ⥤ E} (c : F ⋙ W ≅ H)
    {X K : A} (r : K ≅ X) {U P : B} {V Z : E}
    (f : F.obj K ≅ U) (g : H.obj K ≅ V) (w : W.obj U ≅ Z)
    (k : V ≅ Z)
    (hc : c.hom.app K ≫ g.hom = W.map f.hom ≫ w.hom ≫ k.inv)
    {Q : E} (u : Q ⟶ W.obj P) (θ : P ⟶ F.obj X) (η : Q ⟶ H.obj X)
    (h : u ≫ W.map θ ≫ c.hom.app X = η) :
    u ≫ W.map (θ ≫ (f.symm ≪≫ F.mapIso r).inv) ≫ w.hom =
      (η ≫ (g.symm ≪≫ H.mapIso r).inv) ≫ k.hom := by
  have n := c.hom.naturality r.inv
  simp only [Functor.comp_map] at n
  rw [← h]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% n, ← Category.assoc (c.hom.app K), hc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack.CotangentLocal
