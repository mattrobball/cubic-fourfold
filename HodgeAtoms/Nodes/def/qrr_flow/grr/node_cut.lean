module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.total_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β

namespace OneNodeCut

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k}

/-- The stack of stable maps cut at one node. -/
abbrev stack (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e) : StackOver B₀ := StackOver.twoFibreProduct C.test C.ι

/-- The stack of stable maps cut at one node is a separated Deligne--Mumford stack of finite type. -/
theorem stack_dm (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e) : IsSeparatedDMFiniteType C.stack :=
  twoFibreProduct_dmFiniteType C.matching_dm C.values_dm C.product_dm C.ι C.test

/-- The first piece of a cut stable map. -/
abbrev first (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e) : StackOver.Hom C.stack M(Y,n₁,β₁) :=
  show C.stack.toOver ⟶ M(Y,n₁,β₁).toOver from StackOver.twoFibreProductFst C.test C.ι ≫ C.x

/-- The second piece of a cut stable map. -/
abbrev second (C : OneNodeCut Y β₁ β₂ β i₁ i₂ e) : StackOver.Hom C.stack M(Y,n₂,β₂) :=
  show C.stack.toOver ⟶ M(Y,n₂,β₂).toOver from StackOver.twoFibreProductFst C.test C.ι ≫ C.y

end OneNodeCut

namespace QrrFlowGRRNodeDatum

variable {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)}
  {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}

/-- The nodes of the stable maps to `F` of one ambient splitting type. -/
abbrev nodes (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) : StackOver B₀ :=
  StackOver.twoFibreProduct D.post D.node

/-- The nodes form a separated Deligne--Mumford stack of finite type. -/
theorem nodes_dm (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) : IsSeparatedDMFiniteType D.nodes :=
  twoFibreProduct_dmFiniteType D.hU hM(A,n+2,d₁+d₂) hM(F,n+2,β) D.node D.post

/-- The stable map to `F` on which a node lies. -/
abbrev toMaps (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) : StackOver.Hom D.nodes M(F,n+1,β) :=
  show D.nodes.toOver ⟶ M(F,n+1,β).toOver from
    StackOver.twoFibreProductFst D.post D.node ≫
      (actualStabilizationStableRange F (n+1) β stable).2.val.2.1

/-- The cotangent line of the left branch at the nodes. -/
def lineAtLeft (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) : StackFiniteLocallyFreeModule D.nodes.X :=
  stackFiniteLocallyFree_pullback
    ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left) D.lineLeft

/-- The cotangent line of the right branch at the nodes. -/
def lineAtRight (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) : StackFiniteLocallyFreeModule D.nodes.X :=
  stackFiniteLocallyFree_pullback
    ((StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left) D.lineRight

/-- The class of a cycle of stable maps on the nodes: pull back to the universal curve and apply the
Gysin map of the node. -/
def nodeClass (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (flat : IsFlatMorphismDMStacks (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left)
    (pure : IsPureRelativeDimensionDMStacks
      (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left 1) :
    CH[M(F,n+1,β)] →ₗ[ℚ] CH[D.nodes] :=
  DirectSum.toModule ℚ ℤ _ fun m => (DirectSum.lof ℚ ℤ _ _).comp
    ((refinedGysin D.hU hM(A,n+2,d₁+d₂) hM(F,n+2,β) D.node D.post 2 D.regular _).comp
      (rationalChowFlatPullback hM(F,n+2,β) hM(F,n+1,β)
        (actualStabilizationStableRange F (n+1) β stable).2.val.2.1 flat 1 pure m))

end QrrFlowGRRNodeDatum

/-- The operator given by the degree `l` part of the Chern character of a bundle and by powers of the
first Chern classes of two lines. -/
def qrrFlowGRRNodeCharacter {Z : StackOver B₀} (hZ : IsSeparatedDMFiniteType Z)
    (E P₁ P₂ : StackFiniteLocallyFreeModule Z.X) (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r)
    (h₁ : ∀ x t, (P₁.pullback x).rank t = 1) (h₂ : ∀ x t, (P₂.pullback x).rank t = 1) (l a c : ℕ) :
    Module.End ℚ CH[Z] :=
  qrrFlowGRRCharacterTotal hZ E r hr l *
    (qrrFlowGRRCharacterTotal hZ P₁ 1 h₁ 1 ^ a * qrrFlowGRRCharacterTotal hZ P₂ 1 h₂ 1 ^ c)

/-- The stable maps to `F` cut at a node of one ambient splitting type, with classes `x₁` and `x₂` of
the two pieces, and the map to the nodes which sends a cut map to the node of the glued map. -/
structure QrrFlowGRRNodeCut {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) (x₁ x₂ : H₂(F)) where
  marks : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+1)
  marks_left : ∀ t : Fin I.card,
    marks (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = (I.orderEmbOfFin rfl t).castSucc
  marks_right : ∀ t : Fin (Iᶜ.card+1), marks (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
    Fin.snoc (α := fun _ => Fin (n+1)) (fun t => (Iᶜ.orderEmbOfFin rfl t).castSucc) (Fin.last n) t
  cut : OneNodeCut F x₁ x₂ β (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) marks
  /-- The node of the glued map. -/
  toNodes : StackOver.Hom cut.stack D.nodes
  flat : IsFlatMorphismDMStacks toNodes.left
  pure : IsPureRelativeDimensionDMStacks toNodes.left 0
  proper : IsProperMorphismDMStacks cut.stack_dm D.nodes_dm toNodes
  /-- The extra marking is placed at the marking to be glued. -/
  stableLeft : x₁ ≠ 0 ∨ 3 ≤ I.card + 1
  sec : ForgettingMarkedSection F (I.card+1) x₁ stableLeft (Fin.last I.card)
  /-- The glued map with the extra marking at the node. -/
  wide : OneNodeCutGluing F (Fin.last (I.card+1)) 0 D.marks
    (show cut.stack.toOver ⟶ M(F,I.card+2,x₁).toOver from cut.first ≫ sec.hom) cut.second
    (show cut.stack.toOver ⟶ M(F,n+2,β).toOver from
      toNodes ≫ StackOver.twoFibreProductFst D.post D.node)
  glued : Nonempty ((toNodes.left ≫ D.toMaps.left :
    cut.stack.X.toSchPseudofunctor ⟶ M(F,n+1,β).X.toSchPseudofunctor) ≅ cut.p.left)
  /-- The two pieces, seen in `A`. -/
  postLeft : StackOver.Hom M(F,I.card+1,x₁) M(A,I.card+1,d₁)
  isPostLeft : QrrFlowGRRPostcomp j postLeft
  postRight : StackOver.Hom M(F,Iᶜ.card+2,x₂) M(A,Iᶜ.card+2,d₂)
  isPostRight : QrrFlowGRRPostcomp j postRight
  left_eq : Nonempty ((toNodes.left ≫ (StackOver.twoFibreProductSnd D.post D.node).left ≫ D.left.left :
    cut.stack.X.toSchPseudofunctor ⟶ M(A,I.card+1,d₁).X.toSchPseudofunctor) ≅
      cut.first.left ≫ postLeft.left)
  right_eq : Nonempty ((toNodes.left ≫ (StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left :
    cut.stack.X.toSchPseudofunctor ⟶ M(A,Iᶜ.card+2,d₂).X.toSchPseudofunctor) ≅
      cut.second.left ≫ postRight.left)
  value_eq : Nonempty ((toNodes.left ≫ D.nodeValue :
    cut.stack.X.toSchPseudofunctor ⟶ (schemeStack F.scheme).toSchPseudofunctor) ≅
      cut.second.left ≫ (evaluationProductMorphism F (Iᶜ.card+2) x₂).left ≫
        schemeStackMap (WidePullback.π (fun _ : Fin (Iᶜ.card+2) => F.over.hom) 0))

end HodgeAtoms
