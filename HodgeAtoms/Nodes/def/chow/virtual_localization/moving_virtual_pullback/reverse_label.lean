module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.co_groth_reverse
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia.api
import Mathlib.CategoryTheory.Groupoid.Basic

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v w r

set_option backward.isDefEq.respectTransparency false in
/-- Reversing the label isomorphism recovers the image of the labelled loop. -/
theorem coGrothReverse_trivialActionLabelIso {C : Type*} [Category* C]
    (P : Cᵒᵖ ⥤ GrpCat.{r}) (F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v,w})
    [∀ U, IsGroupoid (Z.obj U)]
    (q : (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z)
    (U : C) (g : P.obj (op U)) (x : F.obj ⟨op U⟩) :
    let a := P.singleObjSection.toFunctor.obj (op U)
    let y := (q.app ⟨a⟩).toFunctor.obj x
    let t : (⟨U, y⟩ : Z.CoGrothendieck) ⟶ ⟨U, y⟩ :=
      ⟨𝟙 U, (trivialActionLabelIso P F Z q U g x).hom ≫
        (Z.mapId ⟨op U⟩).inv.toNatTrans.app y⟩
    let z : (trivialCoherentAction P F).action.Grothendieck := ⟨a, x⟩
    let l : z ⟶ z := ⟨⟨𝟙 (op U), g⟩, (F.mapId ⟨op U⟩).hom.toNatTrans.app x⟩
    coGrothReverse Z t =
      (grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf P)) Z).map
        ((Pseudofunctor.Grothendieck.map q).map l) := by
  let a := P.singleObjSection.toFunctor.obj (op U)
  let b : a ⟶ a := ⟨𝟙 (op U), g⟩
  let Q := (q.app ⟨a⟩).toFunctor
  let y := Q.obj x
  let d := q.naturality b.toLoc
  let i := F.mapId ⟨op U⟩
  let j := Z.mapId ⟨op U⟩
  have hc : ∀ {D : Type w} [Category.{v} D] {X Y W : D}
      (f : X ⟶ Y) (f' : Y ⟶ X) (h : Y ⟶ W) (h' : W ⟶ Y)
      (u : W ⟶ X) (v : X ⟶ W), f ≫ f' = 𝟙 X → h ≫ h' = 𝟙 Y → u ≫ v = 𝟙 W →
      ((f ≫ h ≫ u) ≫ v) ≫ h' ≫ f' = 𝟙 X := by
    intro D _ X Y W f f' h h' u v hf hh hu
    rw [Category.assoc, Category.assoc, Category.assoc, ← Category.assoc u, hu,
      Category.id_comp, ← Category.assoc h, hh, Category.id_comp, hf]
  dsimp only
  rw [coGrothReverse_eq]
  refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
  rw [eqToHom_refl, Category.id_comp]
  apply IsIso.inv_eq_of_hom_inv_id
  change ((trivialActionLabelIso P F Z q U g x).hom ≫ j.inv.toNatTrans.app y) ≫
    d.inv.toNatTrans.app x ≫ Q.map (i.hom.toNatTrans.app x) = 𝟙 _
  rw [trivialActionLabelIso_hom]
  exact hc (Q.map (i.inv.toNatTrans.app x)) (Q.map (i.hom.toNatTrans.app x))
    (d.hom.toNatTrans.app x) (d.inv.toNatTrans.app x)
    (j.hom.toNatTrans.app y) (j.inv.toNatTrans.app y)
    (by rw [← Q.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app, Q.map_id])
    (Cat.Hom.hom_inv_id_toNatTrans_app d x) (Cat.Hom.hom_inv_id_toNatTrans_app j y)

end HodgeAtoms.Stack
