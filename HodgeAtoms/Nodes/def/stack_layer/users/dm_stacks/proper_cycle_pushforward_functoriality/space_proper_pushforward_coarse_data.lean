module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_data_tuple
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_image_dimension

/-!
# Coarse-space data for the proper pushforward comparison

The geometric half of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_proper_pushforward_comparison`:
for separated finite-type Deligne-Mumford stacks `X, Y, Z` over `Spec K` and proper
`p : X ⟶ Y`, `q : Y ⟶ Z`, there is a `BaseSpaceDimensionSituation` over `Spec K` with good
algebraic spaces `X', Y', Z'` (the coarse moduli spaces), proper `f, g` between them, and
bijections between the generators of the project rational cycle groups (integral closed
substacks of dimension `k`) and the integral closed subspaces of `X', Y', Z'` of
`δ`-dimension `k`, and positive rational weights `mX, mY, mZ` on the integral closed
substacks of dimension `k` of `X, Y, Z`.  The bijections send the cycle image along `f`
(resp. `g`, `f ≫ g`) of the subspace attached to `W` to the subspace attached to the
reduced image of `W` along `p` (resp. `q`, `p ≫ q`), and the weight of `W` times the
library degree over that image, read in `ℚ`, equals the coarse degree of the
reduced-image morphism times the weight of its target substack; the unweighted
equality of degrees is false for non-tame stacks (proposal verdict 272171: for
`[A²/(Z/p)]` in characteristic `p`, `(x, y) ↦ (x, y + x)`, a coarse degree `p` can sit
over a library degree `1`), and the weights absorb exactly this discrepancy.
Cycles of `X', Y', Z'` in every dimension have finite support,
and the identity of `X'` is quasi-compact.  The remaining assembly of cycle-group equivalences from this data is
`space_proper_pushforward_assembly`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Coarse-space data for the comparison of the project proper pushforward with
`AlgebraicGeometry.Space.properPushforwardInDimension`: see the file docstring. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_proper_pushforward_coarse_data"]
theorem spaceProperPushforwardCoarseData {K : Type u} [Field K]
    {X Y Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z)
    (hp : IsProperMorphismDMStacks hX hY p) (hq : IsProperMorphismDMStacks hY hZ q)
    (k : ℤ) :
    ∃ (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
      (X' Y' Z' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u)
      (sX' : X' ⟶ D.space) (sY' : Y' ⟶ D.space) (sZ' : Z' ⟶ D.space)
      (hX' : D.IsGood sX') (hY' : D.IsGood sY') (hZ' : D.IsGood sZ')
      (f : X' ⟶ Y') (g : Y' ⟶ Z')
      (hfB : f ≫ sY' = sX') (hgB : g ≫ sZ' = sY')
      (hfgB : (f ≫ g) ≫ sZ' = sX') (hidB : (𝟙 X') ≫ sX' = sX')
      (hf : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem f)
      (hg : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem g)
      (hfg : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem (f ≫ g))
      (hid : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem (𝟙 X'))
      (ιX : {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
        {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem X' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sX' Z = k})
      (ιY : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
        {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem Y' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sY' Z = k})
      (ιZ : {W : IntegralClosedSubstack Z //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
        {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem Z' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sZ' Z = k})
      (mX : {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℚ)
      (hmX : ∀ w : {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, 0 < mX w)
      (mY : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℚ)
      (hmY : ∀ w : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, 0 < mY w)
      (mZ : {W : IntegralClosedSubstack Z //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℚ)
      (hmZ : ∀ w : {W : IntegralClosedSubstack Z //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, 0 < mZ w),
      (∀ (m : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup D sX' m),
        Function.HasFiniteSupport α.val) ∧
      (∀ (m : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup D sY' m),
        Function.HasFiniteSupport α.val) ∧
      (∀ (m : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup D sZ' m),
        Function.HasFiniteSupport α.val) ∧
      Stacks.AlgebraicGeometry.Space.IsQuasiCompact D.site D.base D.base_mem (𝟙 X') ∧
      (∀ (w : {W : IntegralClosedSubstack X //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
          (V : IntegralClosedSubstack Y)
          (r : StackOver.Hom (w.1.W.toStackOver X) (V.W.toStackOver Y)) (d : ℕ),
        IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties X w.1)
            (closedSubstack_inherits_stack_properties Y V) r →
        Nonempty (((show w.1.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
              r.left) ≫
            (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
              (V.W.inclusionOver Y).left)) ≅
          (show w.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (w.1.W.inclusionOver X).left) ≫
            (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)) →
        HasCoarseDegree w.1 V r d →
        (∀ hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k,
          Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1 = (ιY ⟨V, hV⟩).1) ∧
        (∀ hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k,
          (mX w * (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sX' sY'
              hX' hY' f (ιX w).1 : ℚ)) = (d : ℚ) * mY ⟨V, hV⟩) ∧
        (¬ (V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k) →
          Stacks.AlgebraicGeometry.Space.deltaDimension D sY'
            (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1) < k)) ∧
      (∀ (w : {W : IntegralClosedSubstack Y //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
          (V : IntegralClosedSubstack Z)
          (r : StackOver.Hom (w.1.W.toStackOver Y) (V.W.toStackOver Z)) (d : ℕ),
        IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties Y w.1)
            (closedSubstack_inherits_stack_properties Z V) r →
        Nonempty (((show w.1.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
              r.left) ≫
            (show V.W.toStack.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
              (V.W.inclusionOver Z).left)) ≅
          (show w.1.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (w.1.W.inclusionOver Y).left) ≫
            (show Y.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from q.left)) →
        HasCoarseDegree w.1 V r d →
        (∀ hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k,
          Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sZ' hZ' g (ιY w).1 = (ιZ ⟨V, hV⟩).1) ∧
        (∀ hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k,
          (mY w * (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sY' sZ'
              hY' hZ' g (ιY w).1 : ℚ)) = (d : ℚ) * mZ ⟨V, hV⟩) ∧
        (¬ (V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k) →
          Stacks.AlgebraicGeometry.Space.deltaDimension D sZ'
            (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sZ' hZ' g (ιY w).1) < k)) ∧
      (∀ (w : {W : IntegralClosedSubstack X //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
          (V : IntegralClosedSubstack Z)
          (r : StackOver.Hom (w.1.W.toStackOver X) (V.W.toStackOver Z)) (d : ℕ),
        IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties X w.1)
            (closedSubstack_inherits_stack_properties Z V) r →
        Nonempty (((show w.1.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
              r.left) ≫
            (show V.W.toStack.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
              (V.W.inclusionOver Z).left)) ≅
          (show w.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
            (w.1.W.inclusionOver X).left) ≫
            (show X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from
              (show X.toOver ⟶ Z.toOver from p ≫ q).left)) →
        HasCoarseDegree w.1 V r d →
        (∀ hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k,
          Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sZ' hZ' (f ≫ g) (ιX w).1 =
            (ιZ ⟨V, hV⟩).1) ∧
        (∀ hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k,
          (mX w * (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sX' sZ'
              hX' hZ' (f ≫ g) (ιX w).1 : ℚ)) = (d : ℚ) * mZ ⟨V, hV⟩) ∧
        (¬ (V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k) →
          Stacks.AlgebraicGeometry.Space.deltaDimension D sZ'
            (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sZ' hZ' (f ≫ g) (ιX w).1) < k)) := by
  obtain ⟨D, X', Y', Z', sX', sY', sZ', hX', hY', hZ', f, g, hfB, hgB, hfgB, hidB,
      hf, hg, hfg, hid, ιX, ιY, ιZ, mX, hmX, mY, hmY, mZ, hmZ, eX, eY, eZ, hJac, hδ0,
      hfinX, hfinY, hfinZ, hqc,
      hιX, hιY, hιZ, hcommP, hcommQ, hcommFG, hdegP, hdegQ, hdegFG⟩ :=
    spaceCoarseDataTuple hX hY hZ p q hp hq k
  refine ⟨D, X', Y', Z', sX', sY', sZ', hX', hY', hZ', f, g, hfB, hgB, hfgB, hidB,
    hf, hg, hfg, hid, ιX, ιY, ιZ, mX, hmX, mY, hmY, mZ, hmZ,
    hfinX, hfinY, hfinZ, hqc, ?_, ?_, ?_⟩
  · intro w V r d hr hiso hdeg
    obtain ⟨himg, hdim⟩ := spaceCoarseImageDimension k D sX' sY' hY' f ιX ιY eX eY
      hcommP hιX hιY hJac hδ0 w V r d hr hiso hdeg
    exact ⟨himg, fun hV => hdegP w V r d hr hiso hdeg hV, hdim⟩
  · intro w V r d hr hiso hdeg
    obtain ⟨himg, hdim⟩ := spaceCoarseImageDimension k D sY' sZ' hZ' g ιY ιZ eY eZ
      hcommQ hιY hιZ hJac hδ0 w V r d hr hiso hdeg
    exact ⟨himg, fun hV => hdegQ w V r d hr hiso hdeg hV, hdim⟩
  · intro w V r d hr hiso hdeg
    obtain ⟨himg, hdim⟩ := spaceCoarseImageDimension k D sX' sZ' hZ' (f ≫ g) ιX ιZ eX eZ
      hcommFG hιX hιZ hJac hδ0 w V r d hr hiso hdeg
    exact ⟨himg, fun hV => hdegFG w V r d hr hiso hdeg hV, hdim⟩

end HodgeAtoms.Stack
