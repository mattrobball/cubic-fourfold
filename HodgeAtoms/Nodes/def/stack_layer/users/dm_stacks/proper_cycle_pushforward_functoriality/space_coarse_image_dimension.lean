module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.image_dimension_le
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree_dense_image
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_delta_dimension_eq
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ClosedSubspaceCyclePushforward

/-!
# Integral closed image and dimension drop for one coarse morphism

One-morphism step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_proper_pushforward_coarse_data`:
given a dimension situation `D` over a field, good algebraic spaces `X', Y'`, a morphism
`f : X' ⟶ Y'`, bijections between the integral closed substacks of dimension `k` of stacks
`X, Y` over the field and the integral closed subspaces of `δ`-dimension `k`, and
homeomorphisms of point spaces identifying the point set of each attached subspace with
the closure of the image of the substack and intertwining `f` with a proper morphism
`p : X ⟶ Y`, then for a generator `W` of dimension `k`, an integral closed substack `V`,
a proper reduced-image morphism `r : W ⟶ V` over `p` with a coarse degree: if `V` has
dimension `k` then the integral closed image of the subspace attached to `W` along `f` is
the subspace attached to `V`, and if `V` does not have dimension `k` then the
`δ`-dimension of that image is less than `k`.  Applied to the coarse tuple of
`space_coarse_data_tuple` for `p`, `q` and `p ≫ q`, with the degree clauses supplied there,
this gives `space_proper_pushforward_coarse_data`.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
open HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

namespace HodgeAtoms.Stack

universe u

/-- Integral closed image and dimension drop along one coarse morphism: see the file
docstring. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_image_dimension"]
theorem spaceCoarseImageDimension {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))} {p : StackOver.Hom X Y}
    (k : ℤ)
    (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    {X' Y' : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (sX' : X' ⟶ D.space) (sY' : Y' ⟶ D.space) (hY' : D.IsGood sY')
    (f : X' ⟶ Y')
    (ιX : {W : IntegralClosedSubstack X //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
      {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem X' //
        Stacks.AlgebraicGeometry.Space.deltaDimension D sX' Z = k})
    (ιY : {W : IntegralClosedSubstack Y //
        W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} ≃
      {Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem Y' //
        Stacks.AlgebraicGeometry.Space.deltaDimension D sY' Z = k})
    (eX : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology X.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology D.site D.base D.base_mem X'))
    (eY : @Homeomorph _ _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
      (Stacks.AlgebraicGeometry.Space.pointTopology D.site D.base D.base_mem Y'))
    (hcomm : ∀ x : dmFiniteTypeProperStacks.points X.X,
        Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X' f (eX x) =
          eY (HodgeAtoms.Stack.stackPointsMap p.left x))
    (hιX : ∀ (w : {W : IntegralClosedSubstack X //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
        Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X' (ιX w).1.subspace =
          closure (⇑eX '' Set.range
            (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver X).left)))
    (hιY : ∀ (w : {W : IntegralClosedSubstack Y //
          W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}),
        Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem Y' (ιY w).1.subspace =
          closure (⇑eY '' Set.range
            (HodgeAtoms.Stack.stackPointsMap (w.1.W.inclusionOver Y).left)))
    (hJac : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty D.site D.base D.base_mem D.space
      (fun T : Scheme.{u} => JacobsonSpace T))
    (hδ0 : ∀ b : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space,
      IsClosed ({b} : Set (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space)) →
        D.delta b = 0) :
    ∀ (w : {W : IntegralClosedSubstack X //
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
      (¬ (V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k) →
        Stacks.AlgebraicGeometry.Space.deltaDimension D sY'
          (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1) < k) := by
  intro w V r d hrproper hiso hdeg
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  letI : TopologicalSpace
      (dmFiniteTypeProperStacks.points (V.W.toStackOver Y).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  have hk0 : 0 ≤ k := w.2.2
  have hkW : w.1.dimension = WithBot.some (Int.toNat k : ℕ∞) := w.2.1
  have hcont_sp : ∀ {A B : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom A B),
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology A)
        (dmFiniteTypeProperStacks.pointsTopology B) (stackPointsMap φ) := by
    intro A B φ
    obtain ⟨g, hgcont, hg⟩ := stackPoints_map_continuous φ
    have hgeq : g = stackPointsMap φ := by
      funext x
      induction x using Quot.ind with
      | _ a =>
        rw [stackPointsMap_mk]
        exact hg a
    rw [hgeq] at hgcont
    exact hgcont
  have hdense_set := HasCoarseDegree.dense_image r d hdeg
  have hdense_range : @DenseRange _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) _
      (stackPointsMap r.left) := by
    have hset : {y | ∃ a : StackFieldPoint w.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            (Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :
              StackPoints V.W.toStack))} =
        Set.range (stackPointsMap r.left) := by
      ext y
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨S, hS, x⟩ := a
        exact ⟨Quot.mk _ ⟨S, hS, x⟩, stackPointsMap_mk r.left S hS x⟩
      · rintro ⟨z, rfl⟩
        induction z using Quot.ind with
        | _ a =>
          obtain ⟨S, hS, x⟩ := a
          exact ⟨⟨S, hS, x⟩, stackPointsMap_mk r.left S hS x⟩
    have hdense : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (Set.range (stackPointsMap r.left)) := hset ▸ hdense_set
    exact hdense
  have hfcont : Continuous (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X' f) :=
    Stacks.AlgebraicGeometry.Space.continuous_pointsMap D.site D.base D.base_mem f
  obtain ⟨eiso⟩ := hiso
  have hcomp_r : stackPointsMap (V.W.inclusionOver Y).left ∘ stackPointsMap r.left =
      stackPointsMap ((w.1.W.inclusionOver X).left.vcomp p.left) :=
    stackPointsMap_comp_of_iso r.left (V.W.inclusionOver Y).left
      ((w.1.W.inclusionOver X).left.vcomp p.left) eiso
  have hcomp_p : stackPointsMap p.left ∘
        stackPointsMap (w.1.W.inclusionOver X).left =
      stackPointsMap ((w.1.W.inclusionOver X).left.vcomp p.left) :=
    stackPointsMap_comp_of_iso (w.1.W.inclusionOver X).left p.left
      ((w.1.W.inclusionOver X).left.vcomp p.left) (Iso.refl _)
  have hS : Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem Y'
        (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1).subspace =
      closure (⇑eY '' Set.range (stackPointsMap (V.W.inclusionOver Y).left)) := by
    calc Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem Y'
          (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1).subspace
        = closure (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X' f ''
            Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X'
              (ιX w).1.subspace) :=
          Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.subspacePointSet_closureImage
            D.site D.base D.base_mem hY'.1 (D.isDecentSpace_of_isGood sY' hY') f (ιX w).1
      _ = closure (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X' f ''
            (⇑eX '' Set.range (stackPointsMap (w.1.W.inclusionOver X).left))) := by
          rw [hιX w]
          exact closure_image_closure hfcont
      _ = closure (⇑eY '' Set.range
            (stackPointsMap p.left ∘ stackPointsMap (w.1.W.inclusionOver X).left)) := by
          congr 1
          ext y
          constructor
          · rintro ⟨x', ⟨a, ⟨t, rfl⟩, rfl⟩, rfl⟩
            exact ⟨stackPointsMap p.left (stackPointsMap (w.1.W.inclusionOver X).left t),
              ⟨t, rfl⟩, (hcomm (stackPointsMap (w.1.W.inclusionOver X).left t)).symm⟩
          · rintro ⟨z, ⟨t, rfl⟩, rfl⟩
            exact ⟨⇑eX (stackPointsMap (w.1.W.inclusionOver X).left t),
              ⟨stackPointsMap (w.1.W.inclusionOver X).left t, ⟨t, rfl⟩, rfl⟩,
              hcomm (stackPointsMap (w.1.W.inclusionOver X).left t)⟩
      _ = closure (⇑eY '' Set.range
            (stackPointsMap (V.W.inclusionOver Y).left ∘ stackPointsMap r.left)) := by
          congr 2
          exact congrArg Set.range (hcomp_p.trans hcomp_r.symm)
      _ = closure (⇑eY '' (stackPointsMap (V.W.inclusionOver Y).left ''
            Set.range (stackPointsMap r.left))) := by
          rw [Set.range_comp]
      _ = closure (⇑eY '' Set.range (stackPointsMap (V.W.inclusionOver Y).left)) := by
          have h1 : closure (stackPointsMap (V.W.inclusionOver Y).left ''
                Set.range (stackPointsMap r.left)) =
              closure (Set.range (stackPointsMap (V.W.inclusionOver Y).left)) := by
            calc closure (stackPointsMap (V.W.inclusionOver Y).left ''
                    Set.range (stackPointsMap r.left))
                = closure (stackPointsMap (V.W.inclusionOver Y).left ''
                    closure (Set.range (stackPointsMap r.left))) :=
                  (closure_image_closure (hcont_sp (V.W.inclusionOver Y).left)).symm
              _ = closure (stackPointsMap (V.W.inclusionOver Y).left '' Set.univ) :=
                  congrArg (fun s => closure (stackPointsMap (V.W.inclusionOver Y).left '' s))
                    hdense_range.closure_eq
              _ = closure (Set.range (stackPointsMap (V.W.inclusionOver Y).left)) := by
                  rw [Set.image_univ]
          calc closure (⇑eY '' (stackPointsMap (V.W.inclusionOver Y).left ''
                  Set.range (stackPointsMap r.left)))
              = ⇑eY '' closure (stackPointsMap (V.W.inclusionOver Y).left ''
                    Set.range (stackPointsMap r.left)) :=
                (Homeomorph.image_closure eY _).symm
            _ = ⇑eY '' closure (Set.range (stackPointsMap (V.W.inclusionOver Y).left)) :=
                congrArg (fun s => ⇑eY '' s) h1
            _ = closure (⇑eY '' Set.range (stackPointsMap (V.W.inclusionOver Y).left)) :=
                Homeomorph.image_closure eY _
  refine ⟨fun hV => ?_, fun hnot => ?_⟩
  · exact Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.eq_of_subspacePointSet_eq D hY'.1
      (hS.trans (hιY ⟨V, hV⟩).symm)
  · obtain ⟨hδnn, hδdim⟩ := spaceCoarseDeltaDimensionEq V D sY' hY' eY hJac hδ0
      (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1) hS
    have hdimle : V.dimension ≤ w.1.dimension :=
      image_dimension_le w.1 V r hrproper hdense_set
    rw [hkW, ← hδdim] at hdimle
    have hne : (((Stacks.AlgebraicGeometry.Space.deltaDimension D sY'
          (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1)).toNat : ℕ∞) :
          WithBot ℕ∞) ≠
        ((Int.toNat k : ℕ∞) : WithBot ℕ∞) := by
      intro heq
      exact hnot ⟨hδdim.symm.trans heq, hk0⟩
    have hlt : (((Stacks.AlgebraicGeometry.Space.deltaDimension D sY'
          (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1)).toNat : ℕ∞) :
          WithBot ℕ∞) <
        ((Int.toNat k : ℕ∞) : WithBot ℕ∞) :=
      lt_of_le_of_ne hdimle hne
    have hltNat : (Stacks.AlgebraicGeometry.Space.deltaDimension D sY'
          (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1)).toNat <
        Int.toNat k := by
      exact_mod_cast hlt
    have hδeq : Stacks.AlgebraicGeometry.Space.deltaDimension D sY'
          (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1) =
        ((Stacks.AlgebraicGeometry.Space.deltaDimension D sY'
          (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1)).toNat : ℤ) :=
      (Int.toNat_of_nonneg hδnn).symm
    calc Stacks.AlgebraicGeometry.Space.deltaDimension D sY'
            (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1)
        = ((Stacks.AlgebraicGeometry.Space.deltaDimension D sY'
            (Stacks.AlgebraicGeometry.Space.cycleImageSubspace D sY' hY' f (ιX w).1)).toNat : ℤ) :=
          hδeq
      _ < (Int.toNat k : ℤ) := by exact_mod_cast hltNat
      _ = k := Int.toNat_of_nonneg hk0

end HodgeAtoms.Stack
