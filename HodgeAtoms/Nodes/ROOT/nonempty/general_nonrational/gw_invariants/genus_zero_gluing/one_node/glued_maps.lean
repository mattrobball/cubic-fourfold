module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_maps

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Maps from curves glued at one node and from their pieces to a scheme `Y`. The base `W` carries maps
from the two pieces, the base `Q` carries maps from the glued curves, and these restrict to the maps
of the pieces along `g : Q ⟶ W`. -/
structure GluedMaps {D C L R W Q : StackInGroupoids.{u}} {π : StackInGroupoids.Hom C D}
    {πL : StackInGroupoids.Hom L D} {πR : StackInGroupoids.Hom R D} (N : OneNodeFamily π πL πR)
    {p : StackInGroupoids.Hom W D} {q : StackInGroupoids.Hom Q D} (g : StackInGroupoids.Hom Q W)
    (e : Cell(Q, D; g.vcomp p, q)) (Y : Scheme.{u}) where
  /-- The maps from the first pieces. -/
  fL : StackInGroupoids.Hom (twoFibreProductStack p πL) (schemeStack Y)
  /-- The maps from the second pieces. -/
  fR : StackInGroupoids.Hom (twoFibreProductStack p πR) (schemeStack Y)
  /-- The maps from the glued curves. -/
  f : StackInGroupoids.Hom (twoFibreProductStack q π) (schemeStack Y)
  restrictL : Nonempty (Cell(twoFibreProductStack q πL, schemeStack Y;
    (pulledCurveBaseMap πL g e).vcomp fL, (pulledCurvePiece q N.l N.overL).vcomp f))
  restrictR : Nonempty (Cell(twoFibreProductStack q πR, schemeStack Y;
    (pulledCurveBaseMap πR g e).vcomp fR, (pulledCurvePiece q N.r N.overR).vcomp f))

section
variable {D C L R W Q : StackInGroupoids.{u}} {π : StackInGroupoids.Hom C D}
  {πL : StackInGroupoids.Hom L D} {πR : StackInGroupoids.Hom R D} {N : OneNodeFamily π πL πR}
  {p : StackInGroupoids.Hom W D} {q : StackInGroupoids.Hom Q D} {g : StackInGroupoids.Hom Q W}
  {e : Cell(Q, D; g.vcomp p, q)} {Y : Scheme.{u}}

/-- The value of the maps of the first pieces at their section. -/
abbrev GluedMaps.valueL (F : GluedMaps N g e Y) : StackInGroupoids.Hom W (schemeStack Y) :=
  (pulledCurveSection p N.s N.sectionL).vcomp F.fL

/-- The value of the maps of the second pieces at their section. -/
abbrev GluedMaps.valueR (F : GluedMaps N g e Y) : StackInGroupoids.Hom W (schemeStack Y) :=
  (pulledCurveSection p N.t N.sectionR).vcomp F.fR

end

end HodgeAtoms.Stack
