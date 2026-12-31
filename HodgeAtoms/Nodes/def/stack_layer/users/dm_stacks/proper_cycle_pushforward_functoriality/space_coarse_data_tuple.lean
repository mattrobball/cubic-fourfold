module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_core_data
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_degree_one

/-!
# Coarse-space tuple for the proper pushforward comparison: construction step

Construction step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_proper_pushforward_coarse_data`:
for separated finite-type Deligne-Mumford stacks `X, Y, Z` over `Spec K` and proper
`p : X ⟶ Y`, `q : Y ⟶ Z`, there is a `BaseSpaceDimensionSituation` over `Spec K` with good
algebraic spaces `X', Y', Z'` (the coarse moduli spaces), proper `f, g` between them,
bijections between the integral closed substacks of dimension `k` and the integral closed
subspaces of `δ`-dimension `k`, and positive rational weights `mX, mY, mZ` on the integral
closed substacks of dimension `k` of `X, Y, Z`, homeomorphisms between the stack point
spaces and the space point spaces carrying the point set of each attached subspace to the
closure of the image of the substack, compatible for `p`, `q` and `p ≫ q`, finite support
of cycles in every dimension, quasi-compactness of the identity of `X'`, and the weighted
degree equalities for `f`, `g` and `f ≫ g`: the weight of `W` times the library degree
of the subspace attached to `W` over its integral closed image, read in `ℚ`, equals the
coarse degree of the reduced-image morphism times the weight of its target substack; the
unweighted equality of the degree over the image with the coarse degree is false in
general for non-tame stacks (proposal verdict 272171: for `[A²/(Z/p)]` in characteristic
`p`, `(x, y) ↦ (x, y + x)`, a coarse degree `p` can sit over a library degree `1`), and
the weights absorb exactly this discrepancy; the coarse
moduli data supplied by `space_coarse_core_data` (the coarse spaces, coarse maps, induced
coarse morphisms and restriction identifications) is passed to `space_coarse_degree_one`,
tying `f` to `p` as morphisms.  The remaining
image-equality and dimension-drop clauses are
`space_coarse_image_dimension`; assembling the two gives
`space_proper_pushforward_coarse_data`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
open HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

namespace HodgeAtoms.Stack

universe u

/-- Coarse-space tuple for the proper pushforward comparison, construction step: see the
file docstring. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_data_tuple"]
theorem spaceCoarseDataTuple {K : Type u} [Field K]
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
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, 0 < mZ w)
      (eX : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
        (Stacks.AlgebraicGeometry.Space.pointTopology D.site D.base D.base_mem X'))
      (eY : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
        (Stacks.AlgebraicGeometry.Space.pointTopology D.site D.base D.base_mem Y'))
      (eZ : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology Z.X)
        (Stacks.AlgebraicGeometry.Space.pointTopology D.site D.base D.base_mem Z'))
      (hJac : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty D.site D.base D.base_mem D.space
        (fun T : Scheme.{u} => JacobsonSpace T))
      (hδ0 : ∀ b : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space,
        IsClosed ({b} : Set (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space)) →
          D.delta b = 0),
      (∀ (m : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup D sX' m),
        Function.HasFiniteSupport α.val) ∧
      (∀ (m : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup D sY' m),
        Function.HasFiniteSupport α.val) ∧
      (∀ (m : ℤ) (α : Stacks.AlgebraicGeometry.Space.CycleGroup D sZ' m),
        Function.HasFiniteSupport α.val) ∧
      Stacks.AlgebraicGeometry.Space.IsQuasiCompact D.site D.base D.base_mem (𝟙 X') ∧
      (∀ (w : {W : IntegralClosedSubstack X //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
          Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X' (ιX w).1.subspace =
            closure (⇑eX '' Set.range
              (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver X).left))) ∧
      (∀ (w : {W : IntegralClosedSubstack Y //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
          Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem Y' (ιY w).1.subspace =
            closure (⇑eY '' Set.range
              (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver Y).left))) ∧
      (∀ (w : {W : IntegralClosedSubstack Z //
            W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
          Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem Z' (ιZ w).1.subspace =
            closure (⇑eZ '' Set.range
              (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver Z).left))) ∧
      (∀ x : dmFiniteTypeProperStacks.points X.X,
          Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X' f (eX x) =
            eY (HodgeAtoms.Stack.stackPointsMap p.left x)) ∧
      (∀ x : dmFiniteTypeProperStacks.points Y.X,
          Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem Y' g (eY x) =
            eZ (HodgeAtoms.Stack.stackPointsMap q.left x)) ∧
      (∀ x : dmFiniteTypeProperStacks.points X.X,
          Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X' (f ≫ g) (eX x) =
            eZ (HodgeAtoms.Stack.stackPointsMap
              (show X.toOver ⟶ Z.toOver from p ≫ q).left x)) ∧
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
        ∀ hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k,
          (mX w * (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sX' sY'
              hX' hY' f (ιX w).1 : ℚ)) = (d : ℚ) * mY ⟨V, hV⟩) ∧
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
        ∀ hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k,
          (mY w * (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sY' sZ'
              hY' hZ' g (ιY w).1 : ℚ)) = (d : ℚ) * mZ ⟨V, hV⟩) ∧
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
        ∀ hV : V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k,
          (mX w * (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sX' sZ'
              hX' hZ' (f ≫ g) (ιX w).1 : ℚ)) = (d : ℚ) * mZ ⟨V, hV⟩) := by
  obtain ⟨D, X', Y', Z', sX', sY', sZ', hX', hY', hZ', f, g, hfB, hgB, hfgB, hidB,
      hf, hg, hfg, hid, ιX, ιY, ιZ, eX, eY, eZ, hJac, hδ0, hDbase, MX, MY, MZ, πX, πY, πZ,
      hπX, hπY, hπZ, qMX, qMY, qMZ, hqMX, hqMY, hqMZ, fM, gM, hfMbase, hgMbase, hfgMbase,
      hcompatM, hcompatG, hcompatFG, αX, αY, αZ, hαf, hαg, hαfg, rest⟩ :=
    spaceCoarseCoreData hX hY hZ p q hp hq k
  obtain ⟨mX, hmX, hmXspec, mY, hmY, hmYspec, mZ, hmZ, hmZspec, repX, repY, repZ, rest2⟩ := rest
  obtain ⟨hfinX, hfinY, hfinZ, hqc, hιX, hιY, hιZ, hcommP, hcommQ, hcommFG⟩ := rest2
  have hdegP := spaceCoarseDegreeOne (p := p) hX hY k D hDbase sX' sY' hX' hY' f hfB
    MX MY πX πY hπX hπY qMX qMY hqMX hqMY fM hfMbase hcompatM αX αY hαf ιX ιY eX eY
    hcommP hιX hιY mX hmXspec mY hmYspec repX repY hJac hδ0
  have hdegQ := spaceCoarseDegreeOne (p := q) hY hZ k D hDbase sY' sZ' hY' hZ' g hgB
    MY MZ πY πZ hπY hπZ qMY qMZ hqMY hqMZ gM hgMbase hcompatG αY αZ hαg ιY ιZ eY eZ
    hcommQ hιY hιZ mY hmYspec mZ hmZspec repY repZ hJac hδ0
  have hdegFG := spaceCoarseDegreeOne (p := show X.toOver ⟶ Z.toOver from p ≫ q) hX hZ k D
    hDbase sX' sZ' hX' hZ' (f ≫ g) hfgB
    MX MZ πX πZ hπX hπZ qMX qMZ hqMX hqMZ (fM ≫ gM) hfgMbase hcompatFG αX αZ hαfg
    ιX ιZ eX eZ hcommFG hιX hιZ mX hmXspec mZ hmZspec repX repZ hJac hδ0
  refine ⟨D, X', Y', Z', sX', sY', sZ', hX', hY', hZ', f, g, hfB, hgB, hfgB, hidB,
    hf, hg, hfg, hid, ιX, ιY, ιZ, mX, hmX, mY, hmY, mZ, hmZ,
    eX, eY, eZ, hJac, hδ0, hfinX, hfinY, hfinZ, hqc,
    hιX, hιY, hιZ, hcommP, hcommQ, hcommFG, hdegP, hdegQ, hdegFG⟩

end HodgeAtoms.Stack
