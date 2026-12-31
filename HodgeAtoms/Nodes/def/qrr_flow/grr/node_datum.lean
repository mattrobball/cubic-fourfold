module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

/-- A line bundle on the stack of stable maps whose étale realization is the cotangent line at the
marking `i`. -/
def QrrFlowGRRCotangentBundle (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y)) (i : Fin n)
    (L : StackFiniteLocallyFreeModule M(Y,n,β).X) : Prop :=
  let hM := (stableMapDMRealization_dm Y n β).1
  let p := chosenStableMapMarkedCotangentPresentation Y n β hM
  (∀ x t, (L.pullback x).rank t = 1) ∧
    Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale L) ≅ stackSectionCotangentModule hM p.hU p.π (p.σ i))

/-- The Chern character in degree `l` on all rational Chow groups of a stack. -/
def qrrFlowGRRCharacterTotal {Z : StackOver B₀} (hZ : IsSeparatedDMFiniteType Z)
    (E : StackFiniteLocallyFreeModule Z.X) (r : ℕ) (hr : ∀ x t, (E.pullback x).rank t = r) (l : ℕ) :
    Module.End ℚ CH[Z] :=
  DirectSum.toModule ℚ ℤ _ fun m =>
    (DirectSum.lof ℚ ℤ _ (m - (l : ℤ))).comp ((dmStackChernCharacter Z hZ).1 E r hr l m)

/-- The nodes of the universal curve over the stable maps to `F` of one splitting type `(I, d₁, d₂)`,
seen in an ambient variety `A`: the matched stable maps to `A`, the section of their glued curve at
the node, which is a regular immersion of codimension two in the universal curve over the stable
maps to `A`, and its base change to `F`. -/
structure QrrFlowGRRNodeDatum (F A : SmoothProjectiveComplexVariety) (j : F.over ⟶ A.over) (n : ℕ)
    (β : H₂(F)) (stable : β ≠ 0 ∨ 3 ≤ n + 1) (I : Finset (Fin n)) (d₁ d₂ : H₂(A)) where
  /-- The matched pairs of stable maps to `A`. -/
  U : StackOver B₀
  hU : IsSeparatedDMFiniteType U
  left : StackOver.Hom U M(A,I.card+1,d₁)
  right : StackOver.Hom U M(A,Iᶜ.card+2,d₂)
  matched : IsTwoCartesian left.left right.left ev(A,I.card+1,d₁,Fin.last I.card)
    ev(A,Iᶜ.card+2,d₂,0)
  /-- The matched pairs with an extra marking on the left. -/
  W : StackOver B₀
  wideLeft : StackOver.Hom W M(A,I.card+2,d₁)
  wideRight : StackOver.Hom W M(A,Iᶜ.card+2,d₂)
  wideMatched : IsTwoCartesian wideLeft.left wideRight.left
    ev(A,I.card+2,d₁,Fin.last (I.card+1)) ev(A,Iᶜ.card+2,d₂,0)
  marks : OneNodeMarks (Fin.last (I.card+1)) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+2)
  marks_extra : ∀ h, marks (.inl ⟨0, h⟩) = 0
  marks_left : ∀ (t : Fin I.card) h,
    marks (.inl ⟨t.succ.castSucc, h⟩) = (I.orderEmbOfFin rfl t).castSucc.succ
  marks_right : ∀ (t : Fin (Iᶜ.card+1)) h, marks (.inr ⟨t.succ, h⟩) =
    (Fin.snoc (α := fun _ => Fin (n+1)) (fun t => (Iᶜ.orderEmbOfFin rfl t).castSucc)
      (Fin.last n) t).succ
  glue : StackOver.Hom W M(A,n+2,d₁+d₂)
  gluing : OneNodeCutGluing A (Fin.last (I.card+1)) 0 marks wideLeft wideRight glue
  /-- The extra marking is placed at the marking to be glued. -/
  stableLeft : d₁ ≠ 0 ∨ 3 ≤ I.card + 1
  sec : ForgettingMarkedSection A (I.card+1) d₁ stableLeft (Fin.last I.card)
  toWide : StackOver.Hom U W
  toWide_left : Nonempty ((toWide.left ≫ wideLeft.left :
    U.X.toSchPseudofunctor ⟶ M(A,I.card+2,d₁).X.toSchPseudofunctor) ≅ left.left ≫ sec.hom.left)
  toWide_right : Nonempty ((toWide.left ≫ wideRight.left :
    U.X.toSchPseudofunctor ⟶ M(A,Iᶜ.card+2,d₂).X.toSchPseudofunctor) ≅ right.left)
  /-- The node in the universal curve over the stable maps to `A`. -/
  node : StackOver.Hom U M(A,n+2,d₁+d₂)
  node_eq : Nonempty ((toWide.left ≫ glue.left :
    U.X.toSchPseudofunctor ⟶ M(A,n+2,d₁+d₂).X.toSchPseudofunctor) ≅ node.left)
  regular : IsStackRegularClosedImmersionOfCodimension 2 node.left
  /-- Composition with `j` on the universal curves. -/
  post : StackOver.Hom M(F,n+2,β) M(A,n+2,d₁+d₂)
  isPost : QrrFlowGRRPostcomp j post
  /-- The value at the node of the stable maps to `F`. -/
  nodeValue : (StackOver.twoFibreProduct post node).X.toSchPseudofunctor ⟶
    (schemeStack F.scheme).toSchPseudofunctor
  nodeValue_eq : Nonempty ((nodeValue ≫ schemeStackMap j.left :
    (StackOver.twoFibreProduct post node).X.toSchPseudofunctor ⟶
      (schemeStack A.scheme).toSchPseudofunctor) ≅
    (StackOver.twoFibreProductSnd post node).left ≫ left.left ≫
      ev(A,I.card+1,d₁,Fin.last I.card))
  /-- The cotangent lines of the two branches. -/
  lineLeft : StackFiniteLocallyFreeModule M(A,I.card+1,d₁).X
  isLineLeft : QrrFlowGRRCotangentBundle A (I.card+1) d₁ (Fin.last I.card) lineLeft
  lineRight : StackFiniteLocallyFreeModule M(A,Iᶜ.card+2,d₂).X
  isLineRight : QrrFlowGRRCotangentBundle A (Iᶜ.card+2) d₂ 0 lineRight
  proper : IsProperMorphismDMStacks
    (twoFibreProduct_dmFiniteType hU (stableMapDMRealization_dm A (n+2) (d₁+d₂))
      (stableMapDMRealization_dm F (n+2) β) node post) (stableMapDMRealization_dm F (n+1) β)
    (show (StackOver.twoFibreProduct post node).toOver ⟶ M(F,n+1,β).toOver from
      StackOver.twoFibreProductFst post node ≫
        (actualStabilizationStableRange F (n+1) β stable).2.val.2.1)

namespace QrrFlowGRRNodeDatum

variable {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ} {β : H₂(F)}
  {stable : β ≠ 0 ∨ 3 ≤ n + 1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}

/-- The contribution of the nodes of one splitting type to Riemann--Roch: the Gysin map of the
node on the universal curve, then the Chern character of `E` at the node and the powers `a`, `c` of
the cotangent classes of the two branches, then the pushforward to the stable maps to `F`. -/
def term (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) (r : ℕ)
    (hr : ∀ x t, (E.pullback x).rank t = r)
    (flat : IsFlatMorphismDMStacks (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left)
    (pure : IsPureRelativeDimensionDMStacks
      (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left 1) (l a c : ℕ) :
    Module.End ℚ CH[M(F,n+1,β)] :=
  let hN := stableMapDMRealization_dm F (n+1) β
  let hM := stableMapDMRealization_dm F (n+2) β
  let hA := stableMapDMRealization_dm A (n+2) (d₁+d₂)
  let g := (actualStabilizationStableRange F (n+1) β stable).2.val.2.1
  let Z := StackOver.twoFibreProduct D.post D.node
  let hZ := twoFibreProduct_dmFiniteType D.hU hA hM D.node D.post
  let q := (StackOver.twoFibreProductSnd D.post D.node).left
  let P₁ := stackFiniteLocallyFree_pullback (q ≫ D.left.left) D.lineLeft
  let P₂ := stackFiniteLocallyFree_pullback (q ≫ D.right.left) D.lineRight
  let h₁ := stackFiniteLocallyFree_pullback_rank (q ≫ D.left.left) D.lineLeft 1 D.isLineLeft.1
  let h₂ := stackFiniteLocallyFree_pullback_rank (q ≫ D.right.left) D.lineRight 1 D.isLineRight.1
  let gysin : CH[M(F,n+1,β)] →ₗ[ℚ] CH[Z] := DirectSum.toModule ℚ ℤ _ fun m =>
    (DirectSum.lof ℚ ℤ _ _).comp ((refinedGysin D.hU hA hM D.node D.post 2 D.regular _).comp
      (rationalChowFlatPullback hM hN g flat 1 pure m))
  let push : CH[Z] →ₗ[ℚ] CH[M(F,n+1,β)] := DirectSum.toModule ℚ ℤ _ fun m =>
    (DirectSum.lof ℚ ℤ _ m).comp (chowProperPushforward ℂ m hZ hN _ D.proper)
  push ∘ₗ (qrrFlowGRRCharacterTotal hZ (stackFiniteLocallyFree_pullback D.nodeValue E) r
      (stackFiniteLocallyFree_pullback_rank D.nodeValue E r hr) l *
    (qrrFlowGRRCharacterTotal hZ P₁ 1 h₁ 1 ^ a * qrrFlowGRRCharacterTotal hZ P₂ 1 h₂ 1 ^ c)) ∘ₗ gysin

end QrrFlowGRRNodeDatum

end HodgeAtoms
