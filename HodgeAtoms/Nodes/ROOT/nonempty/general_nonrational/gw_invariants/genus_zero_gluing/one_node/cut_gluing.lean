module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The families of marked maps pulled back along a map to a stable-map stack. -/
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β

/-- The stable maps that `g` attaches to the objects of a stack `Q` over `ℂ` are glued at one node from
those that `x` and `y` attach to them, over the same bases, and the gluing maps of the curves
commute with all arrows of `Q`. -/
structure OneNodeCutGluing (Y : SmoothProjectiveComplexVariety) {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ}
    (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k) {Q : StackOver (Spec (.of ℂ))}
    (x : StackOver.Hom Q M(Y,n₁,β₁)) (y : StackOver.Hom Q M(Y,n₂,β₂))
    (g : StackOver.Hom Q M(Y,k,β)) where
  /-- The gluing data over each object of `Q`. -/
  glue : ∀ z, OneNodeGlued i₁ i₂ e (fam(x,Y,n₁,β₁).obj z) (fam(y,Y,n₂,β₂).obj z)
    (fam(g,Y,k,β).obj z)
  baseLeft : ∀ z, ∃ h, (glue z).baseLeft.hom.left = eqToHom h
  baseRight : ∀ z, ∃ h, (glue z).baseRight.hom.left = eqToHom h
  left_comm : ∀ {z w} (f : z ⟶ w),
    (glue z).left ≫ markedMapCurveMap (fam(g,Y,k,β).map f) =
      markedMapCurveMap (fam(x,Y,n₁,β₁).map f) ≫ (glue w).left
  right_comm : ∀ {z w} (f : z ⟶ w),
    (glue z).right ≫ markedMapCurveMap (fam(g,Y,k,β).map f) =
      markedMapCurveMap (fam(y,Y,n₂,β₂).map f) ≫ (glue w).right

end HodgeAtoms
