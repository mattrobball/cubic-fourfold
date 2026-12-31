module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Every reduced irreducible component of a scheme-theoretic inverse image is contained in that
inverse image. -/
theorem IsInverseImageComponent.isContainedInInverseImage {B : Scheme.{u}} {X Y : StackOver B}
    (f : StackOver.Hom X Y) (V : IntegralClosedSubstack Y) (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f V Z) :
    IsContainedInInverseImage f.left V.W Z.W := hZ.1

/-- Any field object mapping into an integral closed substack is on an inverse-image
component. The morphism need not be flat. -/
@[blueprint "inverse_image_component_exists_of_field_point"]
theorem exists_inverseImageComponent_of_fieldPoint
    {B : Scheme.{u}} {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (f : StackOver.Hom X Y) (V : IntegralClosedSubstack Y)
    (a : StackFieldPoint X.X.toSchPseudofunctor)
    (ha : V.W.objects.prop ⟨op a.S⟩ ((f.left.app ⟨op a.S⟩).toFunctor.obj a.x)) :
    ∃ W : IntegralClosedSubstack X, IsInverseImageComponent f V W ∧
      W.W.objects.prop ⟨op a.S⟩ a.x := by
  classical
  let f₀ : StackInGroupoids.Hom X.X Y.X := f.left
  let M : ClosedSubstack X.X := V.W.inverseImage f₀
  have hM (Z : ClosedSubstack X.X) :
      Z ≤ M ↔ IsContainedInInverseImage f₀ V.W Z := by
    rw [ClosedSubstack.le_iff, isContainedInInverseImage_iff f₀ V.W Z]
    constructor
    · intro h T x hx
      exact (inverseImage_prop_iff f₀ V.W.objects T x).mpr
        ((V.W.mem_inverseImage_iff f₀ T x).mp (h T x hx))
    · intro h T x hx
      exact (V.W.mem_inverseImage_iff f₀ T x).mpr
        ((inverseImage_prop_iff f₀ V.W.objects T x).mp (h T x hx))
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points M.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology M.toStack
  let _ : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  have ham : M.objects.prop ⟨op a.S⟩ a.x :=
    (V.W.mem_inverseImage_iff f₀ _ _).mpr ha
  let b : StackFieldPoint M.toStack.toSchPseudofunctor := ⟨a.S, a.isSpecOfField, ⟨a.x, ham⟩⟩
  let y : dmFiniteTypeProperStacks.points M.toStack := Quot.mk _ b
  let C := irreducibleComponent y
  obtain ⟨ι, hι, hmk⟩ := M.exists_isClosedEmbedding_points
  have hcl : IsClosed (ι '' C) := hι.isClosedMap _ isClosed_irreducibleComponent
  have hirr : IsIrreducible (ι '' C) :=
    (show IsIrreducible C from isIrreducible_irreducibleComponent).image ι
      hι.continuous.continuousOn
  obtain ⟨W, hW⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible X hX
    (ι '' C) hcl hirr
  refine ⟨W, ⟨(hM W.W).mp ?_, ?_⟩, (hW a).mpr ⟨y, mem_irreducibleComponent, hmk b⟩⟩
  · apply ClosedSubstack.le_iff.mpr
    intro T x hx
    refine IntegralClosedSubstack.map_mem_of_fieldPoints (Y := X.X) W (W.W.inclusionOver X).left M
      (fun c => ?_) T ⟨x, hx⟩
    obtain ⟨t, _, ht⟩ := (hW ⟨c.S, c.isSpecOfField, c.x.obj⟩).mp c.x.property
    obtain ⟨d, rfl⟩ := Quot.exists_rep t
    exact M.mem_of_points_eq ⟨c.S, c.isSpecOfField, c.x.obj⟩
      ⟨d.S, d.isSpecOfField, d.x.obj⟩ (ht.symm.trans (hmk d)) d.x.property
  · intro W' hW' hle
    have hl := ClosedSubstack.le_iff.mp ((hM W'.W).mpr hW')
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points W'.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology W'.W.toStack
    let _ : IrreducibleSpace (dmFiniteTypeProperStacks.points W'.W.toStack) := W'.irreducible
    obtain ⟨j, hj, hjmk⟩ := W'.W.exists_isClosedEmbedding_points
    have hsub : ∀ t, j t ∈ Set.range ι := by
      intro t
      obtain ⟨d, rfl⟩ := Quot.exists_rep t
      let u : StackFieldPoint M.toStack.toSchPseudofunctor :=
        ⟨d.S, d.isSpecOfField, ⟨d.x.obj, hl _ _ d.x.property⟩⟩
      exact ⟨Quot.mk _ u, (hmk u).trans (hjmk d).symm⟩
    let g : dmFiniteTypeProperStacks.points W'.W.toStack →
        dmFiniteTypeProperStacks.points M.toStack := fun t => (hsub t).choose
    have hg : ∀ t, ι (g t) = j t := fun t => (hsub t).choose_spec
    have hgj : ι ∘ g = j := funext hg
    have hgc : Continuous g := hι.isInducing.continuous_iff.mpr (by
      rw [hgj]
      exact hj.continuous)
    have hgi : IsIrreducible (Set.range g) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ _).image g hgc.continuousOn
    have hcg : C ⊆ Set.range g := by
      intro t ht
      obtain ⟨d, rfl⟩ := Quot.exists_rep t
      have hd := (hW ⟨d.S, d.isSpecOfField, d.x.obj⟩).mpr ⟨_, ht, hmk d⟩
      let u : StackFieldPoint W'.W.toStack.toSchPseudofunctor :=
        ⟨d.S, d.isSpecOfField, ⟨d.x.obj, ClosedSubstack.le_iff.mp hle _ _ hd⟩⟩
      exact ⟨Quot.mk _ u, hι.injective ((hg _).trans ((hjmk u).trans (hmk d).symm))⟩
    have heq : Set.range g = C := eq_irreducibleComponent hgi.2 hcg
    apply ClosedSubstack.le_iff.mpr
    intro T x hx
    refine IntegralClosedSubstack.map_mem_of_fieldPoints (Y := X.X) W' (W'.W.inclusionOver X).left W.W
      (fun d => ?_) T ⟨x, hx⟩
    apply (hW ⟨d.S, d.isSpecOfField, d.x.obj⟩).mpr
    exact ⟨g (Quot.mk _ d), heq.le (Set.mem_range_self _), (hg _).trans (hjmk d)⟩

end HodgeAtoms.Stack
