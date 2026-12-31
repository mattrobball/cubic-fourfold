module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks

public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The image of a generic point of `D` under the composite from the normalization to
the target is a generic point of the point image of `V₀`, and such a generic point of
`D` exists. Step of `reduced_image_horizontal`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_generic_point_image"]
theorem genericFibre_basisWeight_reducedImage_horizontal_genericPointImage {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (D : {D : IntegralClosedSubstack νM₁.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (V₀ : IntegralClosedSubstack (StackOver.ofAlgSpace M₂))
    (r : StackOver.Hom (D.1.W.toStackOver νM₁.source)
      (V₀.W.toStackOver (StackOver.ofAlgSpace M₂)))
    (hfactor : Nonempty (((show D.1.W.toStack.toSchPseudofunctor ⟶
          V₀.W.toStack.toSchPseudofunctor from r.left) ≫
          (show V₀.W.toStack.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
            (V₀.W.inclusionOver (StackOver.ofAlgSpace M₂)).left)) ≅
        (show D.1.W.toStack.toSchPseudofunctor ⟶ νM₁.source.X.toSchPseudofunctor from
          (D.1.W.inclusionOver νM₁.source).left) ≫
          (show νM₁.source.X.toSchPseudofunctor ⟶
            (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor from
            ((show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack)).left)))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V₀.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack)
        {y | ∃ a : StackFieldPoint D.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V₀.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :
    (∃ ξ : dmFiniteTypeProperStacks.points νM₁.source.X,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X) ξ
        (Set.range D.1.W.pointsMap) ∧
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
        (stackPointsMap (show StackInGroupoids.Hom νM₁.source.X (StackOver.ofAlgSpace M₂).X from
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack).left) ξ) (Set.range V₀.W.pointsMap)) ∧
    ∀ ξ : dmFiniteTypeProperStacks.points νM₁.source.X,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X) ξ
        (Set.range D.1.W.pointsMap) →
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
        (stackPointsMap (show StackInGroupoids.Hom νM₁.source.X (StackOver.ofAlgSpace M₂).X from
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
        (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
          gStack).left) ξ) (Set.range V₀.W.pointsMap) := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.1.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology D.1.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V₀.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points νM₁.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology νM₁.source.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (StackOver.ofAlgSpace M₂).X) :=
    dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X
  set amb : StackInGroupoids.Hom νM₁.source.X (StackOver.ofAlgSpace M₂).X :=
    (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver from
      (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
        νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W) ≫
        gStack).left with hamb
  -- Continuity of the ambient point map, identified with `stackPointsMap amb`.
  have hambcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X)
      (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
      (stackPointsMap amb) := by
    obtain ⟨f0, hf0cont, hf0mk⟩ := stackPoints_map_continuous amb
    have hfeq : f0 = stackPointsMap amb := by
      funext p
      induction p using Quot.ind with
      | _ a =>
        obtain ⟨S, hS, x⟩ := a
        rw [hf0mk ⟨S, hS, x⟩, stackPointsMap_mk]
    rw [← hfeq]
    exact hf0cont
  have hV0cont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
      V₀.W.pointsMap :=
    @Topology.IsEmbedding.continuous _ _ _ _ _
      (ClosedSubstack.pointsMap_embedding V₀.W)
  have hDcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology D.1.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X)
      D.1.W.pointsMap :=
    @Topology.IsEmbedding.continuous _ _ _ _ _
      (ClosedSubstack.pointsMap_embedding D.1.W)
  -- The commutative square on points from `hfactor`.
  obtain ⟨e⟩ := hfactor
  have hsqA : stackPointsMap (V₀.W.inclusionOver (StackOver.ofAlgSpace M₂)).left ∘
        stackPointsMap r.left =
      stackPointsMap (Pseudofunctor.StrongTrans.vcomp
        (D.1.W.inclusionOver νM₁.source).left amb) :=
    stackPointsMap_comp_of_iso r.left _ _ e
  have hsqB : stackPointsMap amb ∘
        stackPointsMap (D.1.W.inclusionOver νM₁.source).left =
      stackPointsMap (Pseudofunctor.StrongTrans.vcomp
        (D.1.W.inclusionOver νM₁.source).left amb) :=
    stackPointsMap_comp_of_iso _ _ _ (Iso.refl _)
  have hsquare : stackPointsMap amb ∘ D.1.W.pointsMap =
      V₀.W.pointsMap ∘ stackPointsMap r.left := by
    rw [← ClosedSubstack.stackPointsMap_inclusionOver νM₁.source D.1.W,
      ← ClosedSubstack.stackPointsMap_inclusionOver (StackOver.ofAlgSpace M₂) V₀.W]
    exact hsqB.trans hsqA.symm
  -- Denseness of the field-point image of `r` is density of its point-map range.
  have hdenseRange : @DenseRange _ (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack) _
      (stackPointsMap r.left) := by
    have hset : {y | ∃ a : StackFieldPoint D.1.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V₀.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} =
        Set.range (stackPointsMap r.left) := by
      ext y
      simp only [Set.mem_ofPred_eq]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨(show dmFiniteTypeProperStacks.points D.1.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩), ?_⟩
        exact stackPointsMap_mk r.left a.S a.isSpecOfField a.x
      · rintro ⟨p, rfl⟩
        induction p using Quot.ind with
        | _ a =>
          obtain ⟨S, hS, x⟩ := a
          refine ⟨⟨S, hS, x⟩, ?_⟩
          exact stackPointsMap_mk r.left S hS x
    show @Dense _ (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack)
      (Set.range (stackPointsMap r.left))
    exact hset ▸ hdense
  -- The closure of the ambient image of `D`'s points is the range of `V₀`'s points.
  have hclosure : @closure _ (dmFiniteTypeProperStacks.pointsTopology
        (StackOver.ofAlgSpace M₂).X)
      (stackPointsMap amb '' Set.range D.1.W.pointsMap) =
      Set.range V₀.W.pointsMap := by
    have himage : stackPointsMap amb '' Set.range D.1.W.pointsMap =
        V₀.W.pointsMap '' Set.range (stackPointsMap r.left) := by
      rw [← Set.range_comp, ← Set.range_comp, hsquare]
      exact rfl
    rw [himage]
    apply Set.Subset.antisymm
    · apply closure_minimal
      · exact Set.image_subset_range _ _
      · exact ClosedSubstack.pointsMap_isClosed_range V₀.W
    · have h1 : V₀.W.pointsMap '' Set.univ ⊆
          @closure _ (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
            (V₀.W.pointsMap '' Set.range (stackPointsMap r.left)) := by
        have hdense' : @closure _ (dmFiniteTypeProperStacks.pointsTopology V₀.W.toStack)
            (Set.range (stackPointsMap r.left)) = Set.univ :=
          hdenseRange.closure_range
        rw [← hdense']
        exact image_closure_subset_closure_image hV0cont
      rwa [Set.image_univ] at h1
  -- Every generic point of the image of `D` maps to a generic point of the image of `V₀`.
  have hall : ∀ ξ : dmFiniteTypeProperStacks.points νM₁.source.X,
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology νM₁.source.X) ξ
        (Set.range D.1.W.pointsMap) →
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
        (stackPointsMap amb ξ) (Set.range V₀.W.pointsMap) := by
    intro ξ hξ
    have h1 := hξ.image hambcont
    rw [hclosure] at h1
    exact h1
  -- Existence: a generic point of `D` in its own point space.
  obtain ⟨η, hη⟩ := integral_points_generic D.1
  have hηimage := hη.image hDcont
  rw [Set.image_univ,
    (ClosedSubstack.pointsMap_isClosed_range D.1.W).closure_eq] at hηimage
  exact ⟨⟨D.1.W.pointsMap η, hηimage, hall _ hηimage⟩, hall⟩

end HodgeAtoms.Stack
