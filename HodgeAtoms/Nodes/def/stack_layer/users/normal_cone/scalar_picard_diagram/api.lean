module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_diagram
import all HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.scalar_picard_diagram

public section

open CategoryTheory

namespace HodgeAtoms.Stack.PicardStackDiagram

variable {B : Type*} [Category* B] {H : PicardStackDiagram B} {h : H.Transition}

/-- The identity comparison of a diagram with monoidal coherences is monoidal. -/
theorem MonoidalCoherences.isMonoidal_mapId (hc : H.MonoidalCoherences h) (U : LocallyDiscrete B) :
    letI := H.monoidal U
    letI := h (𝟙 U)
    NatTrans.IsMonoidal (show (H.diagram.map (𝟙 U)).toFunctor ⟶ 𝟭 (H.diagram.obj U) from
      (H.diagram.mapId U).hom.toNatTrans) :=
  hc.1 U

/-- The composition comparison of a diagram with monoidal coherences is monoidal. -/
theorem MonoidalCoherences.isMonoidal_mapComp (hc : H.MonoidalCoherences h) {U V W : LocallyDiscrete B}
    (f : U ⟶ V) (g : V ⟶ W) :
    letI := H.monoidal U
    letI := H.monoidal V
    letI := H.monoidal W
    letI := h f
    letI := h g
    letI := h (f ≫ g)
    NatTrans.IsMonoidal (show (H.diagram.map (f ≫ g)).toFunctor ⟶
        (H.diagram.map f).toFunctor ⋙ (H.diagram.map g).toFunctor from
      (H.diagram.mapComp f g).hom.toNatTrans) :=
  hc.2 f g

end HodgeAtoms.Stack.PicardStackDiagram
