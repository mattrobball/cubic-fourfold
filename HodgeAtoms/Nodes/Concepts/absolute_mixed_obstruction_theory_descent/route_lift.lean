module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The quotient comparison factors through the specified action cell
if the residual arrow and the structural arrow agree over the classifying stack. -/
theorem exists_atlasRouteLift {X Q S D : StackInGroupoids.{u}}
    {i : X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {l : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {q : Q.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {t : S.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {cell : i ≫ q ≅ l ≫ t}
    (h : IsTwoCartesianWithCell (F := Q) (X := D) (F' := X) (X' := S) q t i l cell)
    {K : SchPseudofunctor.{u}} {v w : K ⟶ X.toSchPseudofunctor}
    {z : K ⟶ Q.toSchPseudofunctor}
    (route : v ≫ i ≅ z) (tailIso : w ≫ i ≅ z) (b : v ≫ l ⟶ w ≫ l)
    (hc : ∀ V x, (q.app V).toFunctor.map (cellAt (route ≪≫ tailIso.symm).hom V x) ≫
        cellAt cell.hom V ((w.app V).toFunctor.obj x) =
      cellAt cell.hom V ((v.app V).toFunctor.obj x) ≫
        (t.app V).toFunctor.map (cellAt b V x)) :
    ∃ e : v ≅ w, (Bicategory.whiskerRightIso e i ≪≫ tailIso).hom = route.hom := by
  obtain ⟨e, he⟩ := exists_two_cell_of_withCell h (route ≪≫ tailIso.symm).hom b hc
  have heq : (Bicategory.whiskerRightIso e i).hom = (route ≪≫ tailIso.symm).hom := by
    refine Pseudofunctor.StrongTrans.homCategory.ext fun V => Cat.Hom₂.ext ?_
    exact NatTrans.ext (funext fun x => (he V x).1)
  refine ⟨e, ?_⟩
  rw [Iso.trans_hom, heq, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

end HodgeAtoms.Stack
