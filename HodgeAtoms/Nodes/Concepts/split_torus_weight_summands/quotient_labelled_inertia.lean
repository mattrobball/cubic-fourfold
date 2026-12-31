module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialCoherentAction
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w z r

set_option backward.isDefEq.respectTransparency false


/-- The label isomorphism for a trivial action of a group presheaf. -/
def trivialActionLabelIso {C : Type u} [Category.{v} C]
    (P : Cᵒᵖ ⥤ GrpCat.{r})
    (F Z : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z})
    (q : (trivialCoherentAction P F).action ⟶
      (Grothendieck.forget (deloopedPresheaf P)).toPseudofunctor.comp Z)
    (U : C) (g : P.obj (op U)) (x : F.obj ⟨op U⟩) :
    let a := (P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩
    (q.app a).toFunctor.obj x ≅ (q.app a).toFunctor.obj x := by
  let a := (P.singleObjSection.toFunctor.toPseudofunctor).obj ⟨op U⟩
  let f : a ⟶ a := (show a.as ⟶ a.as from ⟨𝟙 (op U), g⟩).toLoc
  let qU := (q.app a).toFunctor
  let eY := Cat.Hom.toNatIso (F.mapId ⟨op U⟩)
  let eZ := Cat.Hom.toNatIso (Z.mapId ⟨op U⟩)
  exact qU.mapIso (eY.app x).symm ≪≫
    (Cat.Hom.toNatIso (q.naturality f)).app x ≪≫ eZ.app (qU.obj x)



end HodgeAtoms.Stack
