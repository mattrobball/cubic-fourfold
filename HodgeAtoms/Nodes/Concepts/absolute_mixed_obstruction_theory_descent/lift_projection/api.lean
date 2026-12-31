module
import all HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_lift
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false
section
open Opposite
open Pseudofunctor.CoGrothendieck (map)

/-- The comparison on a fibre conjugates the lifted modification by the two
components of the neutral square. -/
theorem mixedLiftFibre {D B Q H Y : SchPseudofunctor.{0}}
    (a b : D ⟶ B) (A : B ⟶ Q) (q : Q ⟶ H) (p : B ⟶ Y) (n : Y ⟶ H)
    (β : A ≫ q ≅ p ≫ n) (c : a ≫ A ≅ b ≫ A) (z : D.CoGrothendieck) :
    let U := LocallyDiscrete.mk (op z.base)
    let f := (β.inv.as.app U).toNatTrans.app ((a.app U).toFunctor.obj z.fiber) ≫
      (q.app U).toFunctor.map ((c.hom.as.app U).toNatTrans.app z.fiber) ≫
      (β.hom.as.app U).toNatTrans.app ((b.app U).toFunctor.obj z.fiber)
    (Pseudofunctor.CoGrothendieck.ι H z.base).map f =
      (totalModificationComponent β ((map a).obj z)).inv ≫
        (map q).map (totalModificationComponent c z).hom ≫
        (totalModificationComponent β ((map b).obj z)).hom := by
  intro U f
  dsimp only [f]
  rw [Functor.map_comp, Functor.map_comp,
    ← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
  simp only [totalModificationComponent, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv,
    Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
    Pseudofunctor.StrongTrans.isoApp_inv]
  rfl

/-- Project the lifted arrow along a functor with a natural comparison,
then evaluate between two prescribed markings. -/
theorem mixedLiftConjugate {C Q H Z : Type*} [Category* C] [Category* Q] [Category* H] [Category* Z]
    (W : Q ⥤ C) (R : C ⥤ Z) (q : Q ⥤ H) (J : H ⥤ Z)
    (e : q ⋙ J ≅ W ⋙ R) {x y : Q} {u v : C} (i : W.obj x ≅ u) (j : W.obj y ≅ v)
    (c : x ⟶ y) (α : u ⟶ v) (hc : W.map c = i.hom ≫ α ≫ j.inv)
    {s t : H} (l : q.obj x ≅ s) (r : q.obj y ≅ t)
    {U V : Z} (m : J.obj s ≅ U) (n : J.obj t ≅ V)
    (k : R.obj u ⟶ U) (k' : R.obj v ⟶ V)
    (hl : e.inv.app x ≫ J.map l.hom ≫ m.hom = R.map i.hom ≫ k)
    (hr : e.inv.app y ≫ J.map r.hom ≫ n.hom = R.map j.hom ≫ k')
    (g : U ⟶ V) (hg : R.map α ≫ k' = k ≫ g) :
    m.inv ≫ J.map (l.inv ≫ q.map c ≫ r.hom) ≫ n.hom = g := by
  have he : R.map (W.map c) ≫ e.inv.app y = e.inv.app x ≫ J.map (q.map c) :=
    e.inv.naturality c
  apply (cancel_epi m.hom).mp
  apply (cancel_epi (J.map l.hom)).mp
  apply (cancel_epi (e.inv.app x)).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Functor.map_comp]
  rw [← J.map_comp_assoc, l.hom_inv_id, J.map_id, Category.id_comp,
    ← Category.assoc _ m.hom, ← Category.assoc _ _ g, hl,
    ← Category.assoc, ← he, Category.assoc, hr, hc]
  simp only [Functor.map_comp, Category.assoc]
  rw [← R.map_comp_assoc j.inv j.hom, j.inv_hom_id, R.map_id, Category.id_comp, hg]

end
end HodgeAtoms
