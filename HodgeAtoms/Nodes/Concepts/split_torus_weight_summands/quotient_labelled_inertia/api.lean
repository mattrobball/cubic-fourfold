module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia

public section

open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z r

set_option backward.isDefEq.respectTransparency false

/-- The label isomorphism is the naturality isomorphism of `q` at the labelled arrow, between the
unit comparisons of `F` and `Z`. -/
theorem trivialActionLabelIso_hom {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ GrpCat.{r})
    (F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (q : (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z)
    (U : C) (g : P.obj (op U)) (x : F.obj ⟨op U⟩) :
    let a := (P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩
    let f : a ⟶ a := (show a.as ⟶ a.as from ⟨𝟙 (op U), g⟩).toLoc
    (trivialActionLabelIso P F Z q U g x).hom =
      (q.app a).toFunctor.map ((F.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
        (q.naturality f).hom.toNatTrans.app x ≫
          (Z.mapId ⟨op U⟩).hom.toNatTrans.app ((q.app a).toFunctor.obj x) := by
  rfl

end HodgeAtoms.Stack
