module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.SchemeActionLabels

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- All restrictions of a prescribed section of a scheme with action, viewed
in its category of group-labelled points. Test restrictions have unit label. -/
@[blueprint "scheme_action_section_diagram"]
def schemeActionSectionDiagram {S : Scheme.{u}} (G : Grp (Over S))
    (Q : Mod (Over S) G.X) {B : Over S} (s : B ⟶ Q.X) :
    (Over B)ᵒᵖ ⥤ SchemeActionLabels G Q where
  obj W := ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op W.unop.left),
    ⟨⟨W.unop.hom ≫ s⟩⟩⟩
  map {V W} f := ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.map f.unop.left.op,
    Discrete.eqToHom (by
      change (1 : W.unop.left ⟶ G.X) • (f.unop.left ≫ V.unop.hom ≫ s) = W.unop.hom ≫ s
      rw [one_smul, ← Category.assoc, Over.w])⟩
  map_id W := by
    exact Grothendieck.ext _ _ ((yonedaGrp.obj G).singleObjSection.toFunctor.map_id (op W.unop.left)) Discrete.hom_eq
  map_comp f g := by
    exact Grothendieck.ext _ _ ((yonedaGrp.obj G).singleObjSection.toFunctor.map_comp f.unop.left.op g.unop.left.op) Discrete.hom_eq

end HodgeAtoms.Stack
