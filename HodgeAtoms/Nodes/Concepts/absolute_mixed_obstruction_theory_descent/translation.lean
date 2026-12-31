module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.overlap

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Paste the overlap comparison with the inverse action along two projections. -/
theorem cornerCell_overlap_pasting {P Z Q X S D : StackInGroupoids.{u}}
    {v : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {f : Z.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {i : X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {q : Q.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {l : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {n : S.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {R : Z.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (squareIso : v ≫ f ≅ p ≫ i) (β : i ≫ q ≅ l ≫ n) (α : f ≫ q ≅ R)
    {K : SchPseudofunctor.{u}} (first second : K ⟶ P.toSchPseudofunctor)
    (d : first ≫ v ≅ second ≫ v) (w : K ⟶ X.toSchPseudofunctor)
    (tailIso : w ≫ i ≅ (first ≫ p) ≫ i)
    (b : (second ≫ p) ≫ l ⟶ w ≫ l)
    (κ : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.toSchPseudofunctor.obj V),
          (n.app V).toFunctor.obj ((l.app V).toFunctor.obj ((p.app V).toFunctor.obj x)) ⟶
          (R.app V).toFunctor.obj ((v.app V).toFunctor.obj x))
    (hκ : ∀ V x, (q.app V).toFunctor.map (cellAt squareIso.hom V x) ≫
        cellAt β.hom V ((p.app V).toFunctor.obj x) ≫ κ V x =
        cellAt α.hom V ((v.app V).toFunctor.obj x))
    (hm : ∀ V x, (n.app V).toFunctor.map (cellAt b V x) ≫
          cellAt β.inv V ((w.app V).toFunctor.obj x) ≫
          (q.app V).toFunctor.map (cellAt tailIso.hom V x) ≫
          cellAt β.hom V ((p.app V).toFunctor.obj ((first.app V).toFunctor.obj x)) ≫
          κ V ((first.app V).toFunctor.obj x) =
            κ V ((second.app V).toFunctor.obj x) ≫
              (R.app V).toFunctor.map (cellAt d.inv V x)) :
    let routeB := α_ second p i ≪≫ Bicategory.whiskerLeftIso second squareIso.symm ≪≫
      (α_ second v f).symm ≪≫ Bicategory.whiskerRightIso d.symm f ≪≫
      α_ first v f ≪≫ Bicategory.whiskerLeftIso first squareIso ≪≫ (α_ first p i).symm
    ∀ V x, (q.app V).toFunctor.map (cellAt (routeB ≪≫ tailIso.symm).hom V x) ≫
            cellAt β.hom V ((w.app V).toFunctor.obj x) =
          cellAt β.hom V (((second ≫ p).app V).toFunctor.obj x) ≫
            (n.app V).toFunctor.map (cellAt b V x) := by
  intro routeB V x
  have ht : cellAt tailIso.inv V x ≫ cellAt tailIso.hom V x = 𝟙 _ :=
    congrArg (fun a => cellAt a V x) tailIso.inv_hom_id
  have hu := cornerCell_overlap_route (P := P) (Z := Z) (Q := Q) (X := X) (S := S) (D := D)
    (v := v) (p := p) (f := f) (i := i) (q := q) (l := l) (n := n) (R := R)
    squareIso β α V ((first.app V).toFunctor.obj x) ((second.app V).toFunctor.obj x)
    ((w.app V).toFunctor.obj x) (cellAt d.inv V x)
    (cellAt tailIso.hom V x) (cellAt tailIso.inv V x) ht
    ((n.app V).toFunctor.map (cellAt b V x)) (κ V) (hκ V) (hm V x)
  have hr : cellAt (routeB ≪≫ tailIso.symm).hom V x =
      cellAt squareIso.inv V ((second.app V).toFunctor.obj x) ≫
        (f.app V).toFunctor.map (cellAt d.inv V x) ≫
        cellAt squareIso.hom V ((first.app V).toFunctor.obj x) ≫ cellAt tailIso.inv V x := by
    change (𝟙 _ ≫ cellAt squareIso.inv V ((second.app V).toFunctor.obj x) ≫ 𝟙 _ ≫
        (f.app V).toFunctor.map (cellAt d.inv V x) ≫
        𝟙 _ ≫ cellAt squareIso.hom V ((first.app V).toFunctor.obj x) ≫ 𝟙 _) ≫
        cellAt tailIso.inv V x = _
    simp only [Category.id_comp, Category.comp_id, Category.assoc]
  exact (congrArg (fun a => (q.app V).toFunctor.map a ≫ cellAt β.hom V ((w.app V).toFunctor.obj x)) hr).trans hu

end HodgeAtoms.Stack
