module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ}
  {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {Q : StackOver (Spec (.of ℂ))}
  {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)} {g : StackOver.Hom Q M(Y,k,β)}

/-- A class computed from the node of the glued curves and a smoothing family of the universal curve is the
virtual class of the stable maps with a chosen node. -/
theorem OneNodeCutGluing.isNodeClass_of_data {G : OneNodeCutGluing Y i₁ i₂ e x y g} {m : ℤ}
    {c : rationalChowGroup Q.X m} (h : ∃ (hM : IsSeparatedDMFiniteType M(Y,k,β)) (hQ : IsSeparatedDMFiniteType Q)
    (U : StableMapMarkedCotangentPresentation Y k β hM.1) (ν : StackInGroupoids.Hom Q.X U.U)
    (_ : G.IsNode U ν),
    let C : StackOver (Spec (.of ℂ)) := ⟨U.U, U.π.vcomp M(Y,k,β).toBase⟩
    ∃ (hC : IsSeparatedDMFiniteType C) (π : StackOver.Hom C M(Y,k,β)) (_ : π.left = U.π)
      (flat : IsFlatMorphismDMStacks π.left) (one : IsPureRelativeDimensionDMStacks π.left 1)
      (A : GWSmoothingAmbient π),
      let Z := StackOver.twoFibreProduct A.toTotal A.inc
      let hZ : IsSeparatedDMFiniteType Z := twoFibreProduct_dmFiniteType A.nodesDM A.totalDM hC A.inc A.toTotal
      ∃ (u : StackOver.Hom Q Z)
        (_ : Nonempty (Cell(Q.X, U.U; u.left.vcomp (StackOver.twoFibreProductFst A.toTotal A.inc).left, ν)))
        (flat' : IsFlatMorphismDMStacks u.left) (zero : IsPureRelativeDimensionDMStacks u.left 0)
        (d : ℤ) (hd : d + (1 : ℕ) - (2 : ℕ) + (0 : ℕ) = m),
        c = rationalChowReindex hd (rationalChowFlatPullback hQ hZ u flat' 0 zero _
          (refinedGysin A.nodesDM A.totalDM hC A.inc A.toTotal 2 A.regular _
            (rationalChowFlatPullback hC hM π flat 1 one d (virtualFundamentalClass Y k β d))))) :
    G.IsNodeClass c := h

end HodgeAtoms
