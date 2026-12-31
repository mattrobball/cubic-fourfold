module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.generic_stabilizer_order_pos
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_id
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.reduced_image_unique
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.GysinFlatPullbackSquareCanonical
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardClosedImmersionSquare

/-!
# Assembly of the cycle-group equivalences from coarse-space data

Given the data of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_proper_pushforward_coarse_data`
(a dimension situation over `Spec K`, good algebraic spaces `X', Y', Z'`, proper `f, g`,
bijections `ιX, ιY, ιZ` between the generators of the project rational cycle groups and the
integral closed subspaces of `δ`-dimension `k`, finite support of cycles, quasi-compactness
of the identity of `X'`, positive rational weights `mX, mY, mZ` on the integral closed
substacks of dimension `k` of `X, Y, Z`, and compatibility of the bijections with cycle
images and weighted library degrees along `p, q, p ≫ q` — for a coarse degree `d` of
`r : W ⟶ V` with `V` of dimension `k`, the weight `m_X(W)` times the degree of the attached
subspace of `W` over its integral closed image equals `d` times the weight `m_Y(V)` —),
this lemma constructs the rationalized cycle-group
equivalences and the library pushforward maps of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_proper_pushforward_comparison`,
and proves the intertwining for `p, q, p ≫ q` and the identity.  The equivalence attached
to an integral closed substack `W` sends `[W]` to `(m(W) · e(W)⁻¹) ⊗ [ιW]`, where `e(W)` is
the generic stabilizer order; the weights absorb the difference between the coarse degree
of `r` and the degree over the image, which is genuine for non-tame stacks (for
`[A²/(Z/p)]` over a field of characteristic `p` acting by `(x,y) ↦ (x, y+x)`, the coarse
degree is `p` while the degree over the image is `1`; proposal verdict 272171).  The
intertwining is then the value of the project pushforward on
a generator (`cycle_pushforward_single_spec`) read against the library pushforward of a
basis cycle (`properPushforwardInDimension_cycleOfIntegralClosedSubspace` and its
vanishing companion), and the identity clause is
`properCyclePushforwardInDimension_eq_properCyclePushforward` with
`properCyclePushforward_id`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Assembly of the equivalences of the proper pushforward comparison from coarse-space
data: see the file docstring. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_proper_pushforward_assembly"]
theorem spaceProperPushforwardAssembly {K : Type u} [Field K]
    {X Y Z : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z)
    (hp : IsProperMorphismDMStacks hX hY p) (hq : IsProperMorphismDMStacks hY hZ q)
    (k : ℤ)
    (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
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
    (hfinX : ∀ α : Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k, Function.HasFiniteSupport α.val)
    (hfinY : ∀ α : Stacks.AlgebraicGeometry.Space.CycleGroup D sY' k, Function.HasFiniteSupport α.val)
    (hfinZ : ∀ α : Stacks.AlgebraicGeometry.Space.CycleGroup D sZ' k, Function.HasFiniteSupport α.val)
    (hqcX : Stacks.AlgebraicGeometry.Space.IsQuasiCompact D.site D.base D.base_mem (𝟙 X'))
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
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, 0 < mZ w)
    (hcompatp : ∀ (w : {W : IntegralClosedSubstack X //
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
            (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1) < k))
    (hcompatq : ∀ (w : {W : IntegralClosedSubstack Y //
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
            (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sZ' hZ' g (ιY w).1) < k))
    (hcompatfg : ∀ (w : {W : IntegralClosedSubstack X //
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
            (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sZ' hZ' (f ≫ g) (ιX w).1) < k)) :
    ∃ (eX : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k ≃ₗ[ℚ]
        ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k)
      (eY : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 k ≃ₗ[ℚ]
        ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sY' k)
      (eZ : rationalCycleGroupDMStack Z hZ.1 hZ.2.1 hZ.2.2 k ≃ₗ[ℚ]
        ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sZ' k)
      (φf : Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k →ₗ[ℤ]
        Stacks.AlgebraicGeometry.Space.CycleGroup D sY' k)
      (φg : Stacks.AlgebraicGeometry.Space.CycleGroup D sY' k →ₗ[ℤ]
        Stacks.AlgebraicGeometry.Space.CycleGroup D sZ' k)
      (φfg : Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k →ₗ[ℤ]
        Stacks.AlgebraicGeometry.Space.CycleGroup D sZ' k)
      (φid : Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k →ₗ[ℤ]
        Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k),
      (∀ β, φf β = Stacks.AlgebraicGeometry.Space.properPushforwardInDimension D sX' sY' hX' hY'
        f hfB hf k β) ∧
      (∀ β, φg β = Stacks.AlgebraicGeometry.Space.properPushforwardInDimension D sY' sZ' hY' hZ'
        g hgB hg k β) ∧
      (∀ β, φfg β = Stacks.AlgebraicGeometry.Space.properPushforwardInDimension D sX' sZ' hX' hZ'
        (f ≫ g) hfgB hfg k β) ∧
      (∀ β, φid β = Stacks.AlgebraicGeometry.Space.properPushforwardInDimension D sX' sX' hX' hX'
        (𝟙 X') hidB hid k β) ∧
      (∀ β, Stacks.AlgebraicGeometry.Space.properPushforwardInDimension D sX' sX' hX' hX'
        (𝟙 X') hidB hid k β = β) ∧
      (∀ α, eY (cyclePushforward hX hY p hp k α) =
        TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φf (eX α)) ∧
      (∀ α, eZ (cyclePushforward hY hZ q hq k α) =
        TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φg (eY α)) ∧
      (∀ (hpq : IsProperMorphismDMStacks hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q)) (α),
        eZ (cyclePushforward hX hZ (show X.toOver ⟶ Z.toOver from p ≫ q) hpq k α) =
          TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φfg (eX α)) ∧
      (∀ (hidP : IsProperMorphismDMStacks hX hX (𝟙 (StackOver.toOver X))) (α),
        eX (cyclePushforward hX hX (𝟙 (StackOver.toOver X)) hidP k α) =
          TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φid (eX α)) ∧
      (∀ W : {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        eX (Finsupp.single W 1) =
          (mX W * ((genericStabilizerOrder X W.1 : ℚ)⁻¹)) •
            (1 ⊗ₜ[ℤ] Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace
              D sX' k (ιX W).1 (ιX W).2)) ∧
      (∀ W : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        eY (Finsupp.single W 1) =
          (mY W * ((genericStabilizerOrder Y W.1 : ℚ)⁻¹)) •
            (1 ⊗ₜ[ℤ] Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace
              D sY' k (ιY W).1 (ιY W).2)) ∧
      (∀ W : {W : IntegralClosedSubstack Z //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k},
        eZ (Finsupp.single W 1) =
          (mZ W * ((genericStabilizerOrder Z W.1 : ℚ)⁻¹)) •
            (1 ⊗ₜ[ℤ] Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace
              D sZ' k (ιZ W).1 (ιZ W).2)) := by
  classical
  have hstab : ∀ {S : StackOver (Spec (CommRingCat.of K))} (W : IntegralClosedSubstack S),
      (genericStabilizerOrder S W : ℚ) ≠ 0 := fun W =>
    Nat.cast_ne_zero.mpr (genericStabilizerOrder_pos _ _).ne'
  have hcycleOf_congr : ∀ {S' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
      (sS' : S' ⟶ D.space) {Z Z' : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
        D.site D.base D.base_mem S'} (hZ : Z = Z')
      (h1 : Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k)
      (h2 : Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z' = k),
      Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace D sS' k Z h1 =
        Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace D sS' k Z' h2 := by
    intro S' sS' Z Z' hZ h1 h2
    subst hZ
    rfl
  -- Build one equivalence from the data for a single stack/space pair.
  have key : ∀ {S : StackOver (Spec (CommRingCat.of K))}
      (hS : IsDeligneMumford S.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack S ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S)
      {S' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
      (sS' : S' ⟶ D.space)
      (ι : {W : IntegralClosedSubstack S //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
        {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem S' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k})
      (m : {W : IntegralClosedSubstack S //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℚ)
      (hm : ∀ w : {W : IntegralClosedSubstack S //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, 0 < m w)
      (hfinS : ∀ α : Stacks.AlgebraicGeometry.Space.CycleGroup D sS' k,
        Function.HasFiniteSupport α.val),
      ∃ e : rationalCycleGroupDMStack S hS.1 hS.2.1 hS.2.2 k ≃ₗ[ℚ]
          ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sS' k,
        ∀ W, e (Finsupp.single W 1) =
          (m W * ((genericStabilizerOrder S W.1 : ℚ)⁻¹)) •
            (1 ⊗ₜ[ℤ] Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace
              D sS' k (ι W).1 (ι W).2) := by
    intro S hS S' sS' ι m hm hfinS
    have hfincomp : ∀ α : Stacks.AlgebraicGeometry.Space.CycleGroup D sS' k,
        Function.HasFiniteSupport (fun z : {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
          D.site D.base D.base_mem S' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k} => α.val z.1) := by
      intro α
      have hpre : ((fun z : {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
            D.site D.base D.base_mem S' //
            Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k} => z.1) ⁻¹'
          Function.support α.val).Finite :=
        Set.Finite.preimage Subtype.coe_injective.injOn (hfinS α)
      show (Function.support (fun z : {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
          D.site D.base D.base_mem S' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k} => α.val z.1)).Finite
      exact hpre.subset (fun z hz => hz)
    -- The integral cycle group is the finitely supported functions on its basis.
    let toFin : Stacks.AlgebraicGeometry.Space.CycleGroup D sS' k →ₗ[ℤ]
        ({Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem S' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k} →₀ ℤ) :=
      { toFun := fun α => Finsupp.ofSupportFinite (fun z => α.val z.1) (hfincomp α)
        map_add' := by
          intro α β
          ext z
          rfl
        map_smul' := by
          intro n α
          ext z
          rfl }
    have htoFin_apply : ∀ (α : Stacks.AlgebraicGeometry.Space.CycleGroup D sS' k)
        (z : {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
          D.site D.base D.base_mem S' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k}), toFin α z = α.val z.1 :=
      fun α z => rfl
    let fromFin : ({Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
          D.site D.base D.base_mem S' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k} →₀ ℤ) →ₗ[ℤ]
        Stacks.AlgebraicGeometry.Space.CycleGroup D sS' k :=
      Finsupp.linearCombination ℤ (fun z =>
        Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace D sS' k z.1 z.2)
    have hto_from : ∀ α : Stacks.AlgebraicGeometry.Space.CycleGroup D sS' k,
        fromFin (toFin α) = α := by
      intro α
      apply Subtype.ext
      funext Z0
      by_cases hdim : Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z0 = k
      · have hsum : (fromFin (toFin α)).val Z0 =
            ∑ z ∈ (toFin α).support, (toFin α z) *
              Stacks.AlgebraicGeometry.Space.cycleCoeff D z.1 Z0 := by
          simp [fromFin, toFin, Finsupp.linearCombination_apply, Finsupp.sum,
            Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace_coe,
            Finset.sum_apply]
        rw [hsum]
        have hmem : α.val ∈ Stacks.AlgebraicGeometry.Space.cyclesOfDimension D sS' k := α.property
        have hterm : ∀ z : {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
              D.site D.base D.base_mem S' //
              Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k},
            (toFin α z) * Stacks.AlgebraicGeometry.Space.cycleCoeff D z.1 Z0 =
              if z = ⟨Z0, hdim⟩ then α.val Z0 else 0 := by
          intro z
          by_cases hz : z = ⟨Z0, hdim⟩
          · subst hz
            simp [htoFin_apply, Stacks.AlgebraicGeometry.Space.cycleCoeff_self]
          · have hne : Z0 ≠ z.1 := by
              intro h
              apply hz
              exact Subtype.ext h.symm
            simp [htoFin_apply, hz, Stacks.AlgebraicGeometry.Space.cycleCoeff_eq_zero D hne]
        rw [Finset.sum_congr rfl (fun z _ => hterm z), Finset.sum_ite_eq']
        by_cases hzs : (⟨Z0, hdim⟩ : {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
            D.site D.base D.base_mem S' //
            Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k}) ∈ (toFin α).support
        · rw [if_pos hzs]
        · rw [if_neg hzs]
          have h0 : toFin α ⟨Z0, hdim⟩ = 0 := Finsupp.notMem_support_iff.mp hzs
          simpa [htoFin_apply] using h0.symm
      · have hα0 : α.val Z0 = 0 := by
          by_contra hne
          exact hdim (((Stacks.AlgebraicGeometry.Space.mem_cyclesOfDimension_iff D sS' k
            α.val).mp α.property).2 Z0 hne)
        have hsum : (fromFin (toFin α)).val Z0 =
            ∑ z ∈ (toFin α).support, (toFin α z) *
              Stacks.AlgebraicGeometry.Space.cycleCoeff D z.1 Z0 := by
          simp [fromFin, toFin, Finsupp.linearCombination_apply, Finsupp.sum,
            Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace_coe,
            Finset.sum_apply]
        rw [hsum, hα0]
        apply Finset.sum_eq_zero
        intro z _
        have hne : Z0 ≠ z.1 := by
          intro h
          apply hdim
          rw [h]
          exact z.2
        rw [Stacks.AlgebraicGeometry.Space.cycleCoeff_eq_zero D hne, mul_zero]
    have hfrom_to : ∀ β : {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
          D.site D.base D.base_mem S' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k} →₀ ℤ,
        toFin (fromFin β) = β := by
      have hmap : toFin.comp fromFin = LinearMap.id := by
        refine Module.Basis.ext Finsupp.basisSingleOne (fun z => ?_)
        have hz1 : (Finsupp.basisSingleOne z :
            {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
              D.site D.base D.base_mem S' //
              Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k} →₀ ℤ) =
            Finsupp.single z 1 := by
          rw [Finsupp.coe_basisSingleOne]
        rw [hz1]
        simp only [LinearMap.comp_apply, LinearMap.id_apply]
        have hfc : fromFin (Finsupp.single z 1) =
            Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace D sS' k z.1 z.2 := by
          simp [fromFin]
        rw [hfc]
        ext z'
        by_cases hz' : z' = z
        · subst hz'
          simp [htoFin_apply, Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace_coe]
        · have hne : z'.1 ≠ z.1 := fun h => hz' (Subtype.ext h)
          simp [htoFin_apply, hz', Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace_coe,
            Stacks.AlgebraicGeometry.Space.cycleCoeff_eq_zero D hne]
      intro β
      exact LinearMap.congr_fun hmap β
    let eZ : Stacks.AlgebraicGeometry.Space.CycleGroup D sS' k ≃ₗ[ℤ]
        ({Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
          D.site D.base D.base_mem S' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k} →₀ ℤ) :=
      LinearEquiv.ofLinear toFin fromFin
        (LinearMap.ext hfrom_to) (LinearMap.ext hto_from)
    let bG : Module.Basis {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
          D.site D.base D.base_mem S' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k} ℤ
        (Stacks.AlgebraicGeometry.Space.CycleGroup D sS' k) :=
      Module.Basis.map Finsupp.basisSingleOne eZ.symm
    have hbG : ∀ z, bG z =
        Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace D sS' k z.1 z.2 := by
      intro z
      simp [bG, eZ, fromFin, Finsupp.coe_basisSingleOne]
    let bQT := bG.baseChange ℚ
    let u : {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace
          D.site D.base D.base_mem S' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k} → ℚˣ :=
      fun z => Units.mk0 (m (ι.symm z) * ((genericStabilizerOrder S (ι.symm z).1 : ℚ)⁻¹))
        (mul_ne_zero (ne_of_gt (hm _)) (inv_ne_zero (hstab _)))
    let bQTs := bQT.unitsSMul u
    refine ⟨Finsupp.basisSingleOne.equiv bQTs ι, fun W => ?_⟩
    have hW : (Finsupp.single W 1 :
        {W : IntegralClosedSubstack S //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} →₀ ℚ) =
        Finsupp.basisSingleOne W := by
      rw [Finsupp.coe_basisSingleOne]
    rw [hW, Module.Basis.equiv_apply]
    simp [bQTs, bQT, u, Module.Basis.unitsSMul_apply, Module.Basis.baseChange_apply, hbG,
      Units.smul_def]
  obtain ⟨eX, heX⟩ := key hX sX' ιX mX hmX hfinX
  obtain ⟨eY, heY⟩ := key hY sY' ιY mY hmY hfinY
  obtain ⟨eZ, heZ⟩ := key hZ sZ' ιZ mZ hmZ hfinZ
  let φf : Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k →ₗ[ℤ]
      Stacks.AlgebraicGeometry.Space.CycleGroup D sY' k :=
    AddMonoidHom.toIntLinearMap
      { toFun := Stacks.AlgebraicGeometry.Space.properPushforwardInDimension
          D sX' sY' hX' hY' f hfB hf k
        map_zero' := Stacks.AlgebraicGeometry.Space.properPushforwardInDimension_zero
          D sX' sY' hX' hY' f hfB hf k
        map_add' := fun α β =>
          Stacks.AlgebraicGeometry.Space.properPushforwardInDimension_add
            D sX' sY' hX' hY' f hfB hf k α β }
  have hφf : ∀ β, φf β = Stacks.AlgebraicGeometry.Space.properPushforwardInDimension
      D sX' sY' hX' hY' f hfB hf k β := fun β => rfl
  let φg : Stacks.AlgebraicGeometry.Space.CycleGroup D sY' k →ₗ[ℤ]
      Stacks.AlgebraicGeometry.Space.CycleGroup D sZ' k :=
    AddMonoidHom.toIntLinearMap
      { toFun := Stacks.AlgebraicGeometry.Space.properPushforwardInDimension
          D sY' sZ' hY' hZ' g hgB hg k
        map_zero' := Stacks.AlgebraicGeometry.Space.properPushforwardInDimension_zero
          D sY' sZ' hY' hZ' g hgB hg k
        map_add' := fun α β =>
          Stacks.AlgebraicGeometry.Space.properPushforwardInDimension_add
            D sY' sZ' hY' hZ' g hgB hg k α β }
  have hφg : ∀ β, φg β = Stacks.AlgebraicGeometry.Space.properPushforwardInDimension
      D sY' sZ' hY' hZ' g hgB hg k β := fun β => rfl
  let φfg : Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k →ₗ[ℤ]
      Stacks.AlgebraicGeometry.Space.CycleGroup D sZ' k :=
    AddMonoidHom.toIntLinearMap
      { toFun := Stacks.AlgebraicGeometry.Space.properPushforwardInDimension
          D sX' sZ' hX' hZ' (f ≫ g) hfgB hfg k
        map_zero' := Stacks.AlgebraicGeometry.Space.properPushforwardInDimension_zero
          D sX' sZ' hX' hZ' (f ≫ g) hfgB hfg k
        map_add' := fun α β =>
          Stacks.AlgebraicGeometry.Space.properPushforwardInDimension_add
            D sX' sZ' hX' hZ' (f ≫ g) hfgB hfg k α β }
  have hφfg : ∀ β, φfg β = Stacks.AlgebraicGeometry.Space.properPushforwardInDimension
      D sX' sZ' hX' hZ' (f ≫ g) hfgB hfg k β := fun β => rfl
  let φid : Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k →ₗ[ℤ]
      Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k :=
    AddMonoidHom.toIntLinearMap
      { toFun := Stacks.AlgebraicGeometry.Space.properPushforwardInDimension
          D sX' sX' hX' hX' (𝟙 X') hidB hid k
        map_zero' := Stacks.AlgebraicGeometry.Space.properPushforwardInDimension_zero
          D sX' sX' hX' hX' (𝟙 X') hidB hid k
        map_add' := fun α β =>
          Stacks.AlgebraicGeometry.Space.properPushforwardInDimension_add
            D sX' sX' hX' hX' (𝟙 X') hidB hid k α β }
  have hφid : ∀ β, φid β = Stacks.AlgebraicGeometry.Space.properPushforwardInDimension
      D sX' sX' hX' hX' (𝟙 X') hidB hid k β := fun β => rfl
  have hidlib : ∀ β, Stacks.AlgebraicGeometry.Space.properPushforwardInDimension
      D sX' sX' hX' hX' (𝟙 X') hidB hid k β = β := by
    intro β
    rw [Stacks.AlgebraicGeometry.Space.properPushforwardInDimension_eq_properCyclePushforward]
    rw [Stacks.AlgebraicGeometry.Space.properCyclePushforward_congr D sX' hX' sX' hX' rfl
      hidB _ (CategoryTheory.Category.id_comp sX') hqcX k β]
    exact Stacks.AlgebraicGeometry.Space.properCyclePushforward_id D sX' hX' hqcX k β
  -- Intertwining for one morphism, from its compatibility hypothesis.
  have inter : ∀ {S T : StackOver (Spec (CommRingCat.of K))}
      (hS : IsDeligneMumford S.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack S ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack S)
      (hT : IsDeligneMumford T.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack T ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack T)
      {S' T' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
      (sS' : S' ⟶ D.space) (sT' : T' ⟶ D.space)
      (hS' : D.IsGood sS') (hT' : D.IsGood sT')
      (ιS : {W : IntegralClosedSubstack S //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
        {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem S' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sS' Z = k})
      (ιT : {W : IntegralClosedSubstack T //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
        {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem T' //
          Stacks.AlgebraicGeometry.Space.deltaDimension D sT' Z = k})
      (mS : {W : IntegralClosedSubstack S //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℚ)
      (mT : {W : IntegralClosedSubstack T //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℚ)
      (eS : rationalCycleGroupDMStack S hS.1 hS.2.1 hS.2.2 k ≃ₗ[ℚ]
        ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sS' k)
      (eT : rationalCycleGroupDMStack T hT.1 hT.2.1 hT.2.2 k ≃ₗ[ℚ]
        ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sT' k)
      (heS : ∀ W, eS (Finsupp.single W 1) =
        (mS W * ((genericStabilizerOrder S W.1 : ℚ)⁻¹)) •
          (1 ⊗ₜ[ℤ] Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace
            D sS' k (ιS W).1 (ιS W).2))
      (heT : ∀ W, eT (Finsupp.single W 1) =
        (mT W * ((genericStabilizerOrder T W.1 : ℚ)⁻¹)) •
          (1 ⊗ₜ[ℤ] Stacks.AlgebraicGeometry.Space.cycleOfIntegralClosedSubspace
            D sT' k (ιT W).1 (ιT W).2))
      (pST : StackOver.Hom S T) (hpST : IsProperMorphismDMStacks hS hT pST)
      (fST : S' ⟶ T') (hfBST : fST ≫ sT' = sS')
      (hfST : Stacks.AlgebraicGeometry.Space.IsProper D.site D.base D.base_mem fST)
      (φST : Stacks.AlgebraicGeometry.Space.CycleGroup D sS' k →ₗ[ℤ]
        Stacks.AlgebraicGeometry.Space.CycleGroup D sT' k)
      (hφST : ∀ β, φST β = Stacks.AlgebraicGeometry.Space.properPushforwardInDimension
        D sS' sT' hS' hT' fST hfBST hfST k β)
      (hcompat : ∀ (w : {W : IntegralClosedSubstack S //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
          (V : IntegralClosedSubstack T)
          (r : StackOver.Hom (w.1.W.toStackOver S) (V.W.toStackOver T)) (d : ℕ),
        IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S w.1)
            (closedSubstack_inherits_stack_properties T V) r →
        Nonempty (((show w.1.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
              r.left) ≫
            (show V.W.toStack.toSchPseudofunctor ⟶ T.X.toSchPseudofunctor from
              (V.W.inclusionOver T).left)) ≅
          (show w.1.W.toStack.toSchPseudofunctor ⟶ S.X.toSchPseudofunctor from
            (w.1.W.inclusionOver S).left) ≫
            (show S.X.toSchPseudofunctor ⟶ T.X.toSchPseudofunctor from pST.left)) →
        HasCoarseDegree w.1 V r d →
        (∀ hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k,
          Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sT' hT' fST (ιS w).1 =
            (ιT ⟨V, hV⟩).1) ∧
        (∀ hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k,
          (mS w * (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sS' sT'
              hS' hT' fST (ιS w).1 : ℚ)) = (d : ℚ) * mT ⟨V, hV⟩) ∧
        (¬ (V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k) →
          Stacks.AlgebraicGeometry.Space.deltaDimension D sT'
            (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sT' hT' fST (ιS w).1) < k)),
      ∀ α, eT (cyclePushforward hS hT pST hpST k α) =
        TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φST (eS α) := by
    intro S T hS hT S' T' sS' sT' hS' hT' ιS ιT mS mT eS eT heS heT pST hpST fST hfBST hfST
      φST hφST hcompat α
    let φQ : (ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sS' k) →ₗ[ℚ]
        ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sT' k :=
      { toFun := TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φST
        map_add' := fun x y => map_add _ x y
        map_smul' := by
          intro c t
          induction t using TensorProduct.induction_on with
          | zero => simp
          | tmul a β =>
            simp [TensorProduct.map_tmul, TensorProduct.smul_tmul', smul_smul, mul_comm]
          | add x y hx hy => simp [map_add, hx, hy, smul_add] }
    have hφQ_tmul : ∀ (a : ℚ) (β : Stacks.AlgebraicGeometry.Space.CycleGroup D sS' k),
        φQ (a ⊗ₜ[ℤ] β) = a ⊗ₜ[ℤ] φST β :=
      fun a β => TensorProduct.map_tmul _ _ _ _
    have hmap : eT.toLinearMap.comp (cyclePushforward hS hT pST hpST k) =
        φQ.comp eS.toLinearMap := by
      refine Module.Basis.ext Finsupp.basisSingleOne (fun w => ?_)
      have hw1 : (Finsupp.basisSingleOne w :
          {W : IntegralClosedSubstack S //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} →₀ ℚ) =
          Finsupp.single w 1 := by
        rw [Finsupp.coe_basisSingleOne]
      rw [hw1]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      obtain ⟨V, r, d, hrp, hcomm, _hdense, hdeg, hcase, hnot⟩ :=
        cyclePushforward_single_spec hS hT pST hpST k w
      obtain ⟨himg, hdeg2, hlt⟩ := hcompat w V r d hrp hcomm hdeg
      by_cases hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k
      · have hsing : Finsupp.single (⟨V, hV⟩ :
            {W : IntegralClosedSubstack T //
              W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
            ((d : ℚ) * (genericStabilizerOrder T V : ℚ) /
              (genericStabilizerOrder S w.1 : ℚ)) =
            ((d : ℚ) * (genericStabilizerOrder T V : ℚ) /
              (genericStabilizerOrder S w.1 : ℚ)) •
              Finsupp.single (⟨V, hV⟩ :
                {W : IntegralClosedSubstack T //
                  W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) 1 := by
          simp [Finsupp.smul_single]
        rw [hcase hV, hsing, map_smul, heT ⟨V, hV⟩, heS w, map_smul, hφQ_tmul]
        simp only [LinearMap.id_apply, hφST]
        rw [Stacks.AlgebraicGeometry.Space.properPushforwardInDimension_cycleOfIntegralClosedSubspace
          D sS' sT' hS' hT' fST hfBST hfST k (ιS w).1 (ιS w).2
          (by rw [himg hV]; exact (ιT ⟨V, hV⟩).2)]
        rw [hcycleOf_congr sT' (himg hV) _ ((ιT ⟨V, hV⟩).2),
          TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, smul_smul, smul_smul]
        congr 1
        have heV := hstab V
        have heW := hstab w.1
        have hw := hdeg2 hV
        push_cast at hw ⊢
        have hL : (((d : ℚ) * (genericStabilizerOrder T V : ℚ) /
              (genericStabilizerOrder S w.1 : ℚ)) *
              (mT ⟨V, hV⟩ * ((genericStabilizerOrder T V : ℚ)⁻¹))) =
            ((d : ℚ) * mT ⟨V, hV⟩) / (genericStabilizerOrder S w.1 : ℚ) := by
          field_simp [heV, heW]
        rw [hL, ← hw, div_eq_mul_inv, mul_assoc]
        ring
      · rw [hnot hV, map_zero, heS w, map_smul, hφQ_tmul]
        simp only [LinearMap.id_apply, hφST]
        rw [Stacks.AlgebraicGeometry.Space.properPushforwardInDimension_cycleOfIntegralClosedSubspace_eq_zero
          D sS' sT' hS' hT' fST hfBST hfST k (ιS w).1 (ιS w).2 (hlt hV)]
        simp
    simpa [φQ] using LinearMap.congr_fun hmap α
  -- The project pushforward along the identity is the identity, on generators.
  have hidpush : ∀ (hidP : IsProperMorphismDMStacks hX hX (𝟙 (StackOver.toOver X))) (α),
      cyclePushforward hX hX (𝟙 (StackOver.toOver X)) hidP k α = α := by
    intro hidP α
    have hmap : cyclePushforward hX hX (𝟙 (StackOver.toOver X)) hidP k = LinearMap.id := by
      refine Module.Basis.ext Finsupp.basisSingleOne (fun w => ?_)
      have hw1 : (Finsupp.basisSingleOne w :
          {W : IntegralClosedSubstack X //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} →₀ ℚ) =
          Finsupp.single w 1 := by
        rw [Finsupp.coe_basisSingleOne]
      rw [hw1]
      simp only [LinearMap.id_apply]
      obtain ⟨V, r, d, _hrp, hcomm, hdense, hdeg, hcase, _hnot⟩ :=
        cyclePushforward_single_spec hX hX (𝟙 (StackOver.toOver X)) hidP k w
      have hVeq : V = w.1 := by
        apply reducedImage_unique w.1 V w.1 r
          (show StackOver.Hom (w.1.W.toStackOver X) (w.1.W.toStackOver X)
            from 𝟙 (w.1.W.toStackOver X).toOver)
        · exact ⟨hcomm.some.trans
            ((Bicategory.rightUnitor _).trans (Bicategory.leftUnitor _).symm)⟩
        · exact hdense
        · letI : TopologicalSpace (dmFiniteTypeProperStacks.points w.1.W.toStack) :=
            dmFiniteTypeProperStacks.pointsTopology _
          rw [dense_iff_closure_eq]
          apply Set.eq_univ_of_forall
          intro q
          apply subset_closure
          induction q using Quot.ind with
          | mk b => exact ⟨⟨b.S, b.isSpecOfField, b.x⟩, rfl⟩
      subst hVeq
      have hd1 : d = 1 := by
        apply HasCoarseDegree.eq_one_of_comp_inclusion _ hdeg
        exact ⟨hcomm.some.trans (Bicategory.rightUnitor _)⟩
      rw [hcase w.2, hd1]
      simp [hstab w.1]
    simpa using LinearMap.congr_fun hmap α
  refine ⟨eX, eY, eZ, φf, φg, φfg, φid, hφf, hφg, hφfg, hφid, hidlib, ?_, ?_, ?_, ?_,
    heX, heY, heZ⟩
  · intro α
    exact inter hX hY sX' sY' hX' hY' ιX ιY mX mY eX eY heX heY p hp f hfB hf φf hφf
      hcompatp α
  · intro α
    exact inter hY hZ sY' sZ' hY' hZ' ιY ιZ mY mZ eY eZ heY heZ q hq g hgB hg φg hφg
      hcompatq α
  · intro hpq α
    exact inter hX hZ sX' sZ' hX' hZ' ιX ιZ mX mZ eX eZ heX heZ
      (show X.toOver ⟶ Z.toOver from p ≫ q) hpq (f ≫ g) hfgB hfg φfg hφfg hcompatfg α
  · intro hidP α
    rw [hidpush hidP α]
    have hmapid : ∀ t : ℚ ⊗[ℤ] Stacks.AlgebraicGeometry.Space.CycleGroup D sX' k,
        TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) φid t = t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul a β => simp [TensorProduct.map_tmul, hφid β, hidlib β]
      | add x y hx hy => simp [hx, hy]
    exact (hmapid _).symm

end HodgeAtoms.Stack
