module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack

/-- An ordered central marked family over the fixed target with distinct
slots for its attached branches. The ambient family is their pushout
along the attaching sections, with all unattached markings retained. -/
structure BigJFixedStarFamily {S : Scheme.{0}} {Y F : Over S} (i : F ⟶ Y)
    {B : Over S} {m : ℕ} (G : MarkedMapObject Y.hom B.hom (m+1)) where
  /-- Number of slots other than the output. -/
  slots : ℕ
  /-- Indices of nontrivial branches. -/
  I : Type
  finite : Finite I
  /-- Attachment slot of each branch on the centre. -/
  slot : I ↪ Fin slots
  /-- The central marked map. -/
  centre : MarkedMapObject F.hom B.hom (slots+1)
  /-- Number of original inputs on each branch. -/
  count : I → ℕ
  /-- The last mark on each branch is its attaching mark. -/
  arm : ∀ j, MarkedMapObject Y.hom B.hom (count j + 1)
  stable : centre.of.obj.IsStableMap
  stableArm : ∀ j, (arm j).of.obj.IsStableMap
  /-- Inclusion of the centre into the original domain. -/
  left : centre.of.obj.curve.total ⟶ G.of.obj.curve.total
  /-- Inclusion of each branch. -/
  right : ∀ j, (arm j).of.obj.curve.total ⟶ G.of.obj.curve.total
  closed : IsClosedImmersion left
  closedArm : ∀ j, IsClosedImmersion (right j)
  base : left ≫ G.of.obj.curve.toBase = centre.of.obj.curve.toBase
  baseArm : ∀ j, right j ≫ G.of.obj.curve.toBase = (arm j).of.obj.curve.toBase
  map : left ≫ G.of.obj.map ≫ pullback.fst _ _ =
    centre.of.obj.map ≫ pullback.fst _ _ ≫ i.left
  mapArm : ∀ j, right j ≫ G.of.obj.map ≫ pullback.fst _ _ =
    (arm j).of.obj.map ≫ pullback.fst _ _
  output : centre.of.obj.curve.marking (Fin.last slots) ≫ left =
    G.of.obj.curve.marking (Fin.last m)
  attach : ∀ j, centre.of.obj.curve.marking (slot j).castSucc ≫ left =
    (arm j).of.obj.curve.marking (Fin.last _) ≫ right j
  inputs : ∀ t : B.left ⟶ G.of.obj.curve.total,
    (∃ a : Fin m, G.of.obj.curve.marking a.castSucc = t) ↔
    (∃ w : Fin slots, w ∉ Set.range slot ∧ centre.of.obj.curve.marking w.castSucc ≫ left = t) ∨
      ∃ j, ∃ a : Fin (count j), (arm j).of.obj.curve.marking a.castSucc ≫ right j = t
  glue : ∀ (Z : Scheme.{0}) (u : centre.of.obj.curve.total ⟶ Z)
    (v : ∀ j, (arm j).of.obj.curve.total ⟶ Z),
    (∀ j, centre.of.obj.curve.marking (slot j).castSucc ≫ u =
      (arm j).of.obj.curve.marking (Fin.last _) ≫ v j) →
    ∃! a : G.of.obj.curve.total ⟶ Z, left ≫ a = u ∧ ∀ j, right j ≫ a = v j
end HodgeAtoms
