module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.smoothing_target.fibre_degree
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β

/-- Postcomposition with a map of targets, preserving the marked curve naturally in families. -/
def QrrFlowGRRPostcomp {Y A : SmoothProjectiveComplexVariety} (j : Y.over ⟶ A.over)
    {n : ℕ} {β : H₂(Y)} {d : H₂(A)} (g : StackOver.Hom M(Y,n,β) M(A,n,d)) : Prop :=
  let L := stableMapFamily Y n β
  let R := fam(g,A,n,d)
  ∃ (c : ∀ z, (L.obj z).fiber.of.obj.curve.total ≅ (R.obj z).fiber.of.obj.curve.total)
    (b : ∀ z, (L.obj z).base ≅ (R.obj z).base),
    (∀ z, ∃ h, (b z).hom.left = eqToHom h) ∧
    (∀ z, (c z).hom ≫ (R.obj z).fiber.of.obj.curve.toBase =
      (L.obj z).fiber.of.obj.curve.toBase ≫ (b z).hom.left) ∧
    (∀ z i, (L.obj z).fiber.of.obj.curve.marking i ≫ (c z).hom =
      (b z).hom.left ≫ (R.obj z).fiber.of.obj.curve.marking i) ∧
    (∀ z, (c z).hom ≫ (R.obj z).fiber.of.obj.map ≫ pullback.fst A.structureMap (R.obj z).base.hom =
      (L.obj z).fiber.of.obj.map ≫ pullback.fst Y.structureMap (L.obj z).base.hom ≫ j.left) ∧
    (∀ z w (f : z ⟶ w), (c z).hom ≫ markedMapCurveMap (R.map f) =
      markedMapCurveMap (L.map f) ≫ (c w).hom)

end HodgeAtoms
