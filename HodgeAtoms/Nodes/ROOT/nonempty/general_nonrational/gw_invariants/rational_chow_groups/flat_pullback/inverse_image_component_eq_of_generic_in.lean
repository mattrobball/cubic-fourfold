module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.eq_of_W_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- If `Z` and `Z'` are inverse-image components of the same `V` along `f`, and a point of
`|X|` is a scheme-witnessed generic of `Z` that also lies in the point-image of `Z'`, then
`Z = Z'`. -/
@[blueprint "inverse_image_component_eq_of_generic_in"]
theorem inverseImageComponent_eq_of_generic_in {B : Scheme.{u}}
    {X Y : StackOver B} (f : StackOver.Hom X Y)
    (V : IntegralClosedSubstack Y)
    (Z Z' : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f V Z) (hZ' : IsInverseImageComponent f V Z')
    (y : dmFiniteTypeProperStacks.points X.X)
    (hyZ : IsSubstackGenericPointImage X.X Z.W y)
    (hyZ' : y ∈ Set.range Z'.W.pointsMap) : Z = Z' := by
  classical
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  -- Closed embedding |Z| → |X| is pointsMap.
  have hce : Topology.IsClosedEmbedding Z.W.pointsMap :=
    ⟨Z.W.pointsMap_embedding, Z.W.pointsMap_isClosed_range⟩
  -- Unpack the scheme-witnessed generic: y = pointsMap(η) with η generic on |Z|.
  obtain ⟨T, t, x, hηgen, hyeq⟩ := hyZ
  let η : dmFiniteTypeProperStacks.points Z.W.toStack :=
    dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack T t x
  have hy_eq : y = Z.W.pointsMap η := by
    dsimp [η]
    rw [← hyeq]
    simp only [dmFiniteTypeProperStacks_pointOfScheme]
    -- `objects.ι` and `inclusionOver.left` agree (Over.homMk).
    show StackPoints.ofScheme
        (t.vcomp (ClosedSubstack.inclusionOver X Z.W).left) x =
      Z.W.pointsMap (StackPoints.ofScheme t x)
    exact (ClosedSubstack.pointsMap_ofScheme X Z.W T t x).symm
  -- closure {y} = range(pointsMap of Z).
  have hycl : closure ({y} : Set (dmFiniteTypeProperStacks.points X.X)) =
      Set.range Z.W.pointsMap := by
    rw [hy_eq, ← Set.image_singleton, hce.closure_image_eq, hηgen, Set.image_univ]
  -- range Z ⊆ range Z': y ∈ range Z' and range Z' closed ⇒ closure {y} ⊆ range Z'.
  have hsub : Set.range Z.W.pointsMap ⊆ Set.range Z'.W.pointsMap := by
    rw [← hycl]
    exact (Z'.W.pointsMap_isClosed_range).closure_subset_iff.mpr
      (Set.singleton_subset_iff.mpr hyZ')
  -- carrier_le: range inclusion ⇒ Z.W ≤ Z'.W.
  have hle : Z.W ≤ Z'.W := by
    apply ClosedSubstack.le_iff.mpr
    intro T' x' hx'
    let i := (ClosedSubstack.inclusionOver X Z.W).left
    refine HodgeAtoms.Stack.IntegralClosedSubstack.map_mem_of_fieldPoints Z i Z'.W ?_ T' ⟨x', hx'⟩
    intro a
    let a₀ : StackFieldPoint X.X.toSchPseudofunctor :=
      ⟨a.S, a.isSpecOfField, (i.app ⟨op a.S⟩).toFunctor.obj a.x⟩
    have ha : Z.W.pointsMap (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈
        Set.range Z'.W.pointsMap := hsub (Set.mem_range_self _)
    obtain ⟨b, hb⟩ := ha
    change Z'.W.pointsMap b = (Quot.mk _ ⟨a₀.S, a₀.isSpecOfField, a₀.x⟩ :
      StackPoints X.X) at hb
    revert hb
    induction b using Quot.ind with
    | mk b =>
      intro hb
      let b₀ : StackFieldPoint X.X.toSchPseudofunctor :=
        ⟨b.S, b.isSpecOfField, b.x.obj⟩
      exact Z'.W.mem_of_points_eq a₀ b₀ hb.symm b.x.property
  -- Maximality of Z among inverse-image components: Z ≤ Z' ⇒ Z' ≤ Z.
  have hle' : Z'.W ≤ Z.W := hZ.2 Z' hZ'.1 hle
  exact integralClosedSubstack_eq_of_W_eq (le_antisymm hle hle')

end HodgeAtoms.Stack
