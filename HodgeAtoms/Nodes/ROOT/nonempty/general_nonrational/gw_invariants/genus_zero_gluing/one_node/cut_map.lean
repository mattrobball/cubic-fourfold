module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing_exists

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
/-- The value at the mark `i` of the stable map that `f` attaches to the object `q`. -/
local notation "val(" f "," Y "," n "," β "," i "," T "," q ")" =>
  pt (yoneda.obj (schemePower (SmoothProjectiveComplexVariety.over Y) n).left)
    (((evaluationProductMorphism Y n β).left.app ⟨op T⟩).toFunctor.obj
      (((Over.Hom.left f).app ⟨op T⟩).toFunctor.obj q)) ≫
    WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i
/-- The families of marked maps pulled back along a map to a stable-map stack. -/
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β

/-- **Gluing at one node.** Let a proper stack `Q` carry two stable maps to `Y`, of classes `β₁` and
`β₂`, with the same value at one mark of each. Gluing the curves there gives a proper map from `Q`
to the stable maps of class `β₁ + β₂`. Over every object of `Q` its family is glued from the two
given families, over the same base, and the gluing maps are compatible with all arrows of `Q`. -/
theorem oneNode_cutMap (Y : SmoothProjectiveComplexVariety) (β₁ β₂ β : H₂(Y)) (hβ : β₁ + β₂ = β)
    {n₁ n₂ k : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k)
    {Q : StackOver (Spec (.of ℂ))} (hQ : IsSeparatedDMFiniteType Q)
    (hQp : dmFiniteTypeProperStacks.IsProperStack Q) (hM : IsSeparatedDMFiniteType M(Y,k,β))
    (x : StackOver.Hom Q M(Y,n₁,β₁)) (y : StackOver.Hom Q M(Y,n₂,β₂))
    (h : ∀ (T : Scheme.{0}) (q : Q.X.toSchPseudofunctor.obj ⟨op T⟩),
      val(x,Y,n₁,β₁,i₁,T,q) = val(y,Y,n₂,β₂,i₂,T,q)) :
    ∃ g : StackOver.Hom Q M(Y,k,β), IsProperMorphismDMStacks hQ hM g ∧
      Nonempty (OneNodeCutGluing Y i₁ i₂ e x y g) := by
  obtain ⟨g, G⟩ := exists_oneNodeCutGluing Y β₁ β₂ β hβ i₁ i₂ e x y h
  exact ⟨g, properDMStack_hom_isProper hQ hM hQp g, G⟩

end HodgeAtoms
