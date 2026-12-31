module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.translation

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {P Z Q X S D : StackInGroupoids.{u}}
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

/-- Compare two atlas trivializations at the points of an overlap using
the specified translation and the underlying base arrow. -/
def IsAtlasTranslationComparison : Prop :=
  ∃ (b : (second ≫ p) ≫ l ⟶ w ≫ l)
    (κ : ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : P.toSchPseudofunctor.obj V),
          (n.app V).toFunctor.obj ((l.app V).toFunctor.obj ((p.app V).toFunctor.obj x)) ⟶
          (R.app V).toFunctor.obj ((v.app V).toFunctor.obj x)),
    (∀ V x, (q.app V).toFunctor.map (cellAt squareIso.hom V x) ≫
        cellAt β.hom V ((p.app V).toFunctor.obj x) ≫ κ V x =
        cellAt α.hom V ((v.app V).toFunctor.obj x)) ∧
    ∀ V x, (n.app V).toFunctor.map (cellAt b V x) ≫
          cellAt β.inv V ((w.app V).toFunctor.obj x) ≫
          (q.app V).toFunctor.map (cellAt tailIso.hom V x) ≫
          cellAt β.hom V ((p.app V).toFunctor.obj ((first.app V).toFunctor.obj x)) ≫
          κ V ((first.app V).toFunctor.obj x) =
            κ V ((second.app V).toFunctor.obj x) ≫
              (R.app V).toFunctor.map (cellAt d.inv V x)

/-- The component comparison computes the projected overlap arrow. -/
theorem IsAtlasTranslationComparison.paste
    (h : IsAtlasTranslationComparison (P := P) (Z := Z) (Q := Q) (X := X) (S := S) (D := D)
      (v := v) (p := p) (f := f) (i := i) (q := q) (l := l) (n := n) (R := R)
      squareIso β α first second d w tailIso) :
    let routeB := α_ second p i ≪≫ Bicategory.whiskerLeftIso second squareIso.symm ≪≫
      (α_ second v f).symm ≪≫ Bicategory.whiskerRightIso d.symm f ≪≫
      α_ first v f ≪≫ Bicategory.whiskerLeftIso first squareIso ≪≫ (α_ first p i).symm
    ∃ b : (second ≫ p) ≫ l ⟶ w ≫ l,
    ∀ V x, (q.app V).toFunctor.map (cellAt (routeB ≪≫ tailIso.symm).hom V x) ≫
            cellAt β.hom V ((w.app V).toFunctor.obj x) =
          cellAt β.hom V (((second ≫ p).app V).toFunctor.obj x) ≫
            (n.app V).toFunctor.map (cellAt b V x) := by
  intro routeB
  obtain ⟨b, κ, hκ, hm⟩ := h
  exact ⟨b, cornerCell_overlap_pasting (P := P) (Z := Z) (Q := Q) (X := X) (S := S) (D := D)
    (v := v) (p := p) (f := f) (i := i) (q := q) (l := l) (n := n) (R := R)
    squareIso β α first second d w tailIso b κ hκ hm⟩

/-- Cartesian lifting turns the transport comparison into an isomorphism
upstairs whose composite with the translation is the overlap arrow. -/
theorem IsAtlasTranslationComparison.lift
    (hc : IsTwoCartesianWithCell (F := Q) (X := D) (F' := X) (X' := S) q n i l β)
    (h : IsAtlasTranslationComparison (P := P) (Z := Z) (Q := Q) (X := X) (S := S) (D := D)
      (v := v) (p := p) (f := f) (i := i) (q := q) (l := l) (n := n) (R := R)
      squareIso β α first second d w tailIso) :
    let routeB := α_ second p i ≪≫ Bicategory.whiskerLeftIso second squareIso.symm ≪≫
      (α_ second v f).symm ≪≫ Bicategory.whiskerRightIso d.symm f ≪≫
      α_ first v f ≪≫ Bicategory.whiskerLeftIso first squareIso ≪≫ (α_ first p i).symm
    ∃ e : second ≫ p ≅ w, (Bicategory.whiskerRightIso e i ≪≫ tailIso).hom = routeB.hom := by
  intro routeB
  obtain ⟨b, hb⟩ := h.paste
  exact exists_atlasRouteLift hc (v := second ≫ p) (w := w) routeB tailIso b hb

end HodgeAtoms.Stack
