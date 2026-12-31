module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api

/-! # The stable maps of a fixed class: closure under isomorphisms and finiteness -/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Being stable of degree `β` does not change along an isomorphism of families. -/
theorem degreeStableMapProperty_closedUnderIso (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) :
    ((degreeStableMapProperty Y n β).prop s).IsClosedUnderIsomorphisms := by
  refine ⟨fun {A B} e h => ?_⟩
  have hdeg : (markedMapDegreeObjectProperty Y.structureMap n β).IsClosedUnderIsomorphisms :=
    ((arbitraryBaseStableMapHomologicalDegreeSubstack_baseChange.{0} Y n).1 β).choose_spec.1
  have hd : ((markedMapDegreeObjectProperty Y.structureMap n β).prop s).IsClosedUnderIsomorphisms :=
    hdeg.isClosedUnderIsomorphisms _
  refine degreeStableMapProperty_intro
    (hd.of_iso e (degreeStableMapProperty_degree h)) (stableMapObjectProperty_prop_iff.mpr ?_)
  exact (stableMapObjectProperty_prop_iff.mp (degreeStableMapProperty_stable h)).of_iso
    ((ObjectProperty.ι _).mapIso e.hom.iso)

/-- The stack of stable maps of class `β` is locally of finite type over the complex numbers. -/
theorem degreeStableMaps_isLocallyOfFiniteType (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∃ (hG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
        IsGroupoid ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨T⟩))
      (hS : (degreeStableMapProperty Y n β).fullsubcategory.IsStack
        (Scheme.fppfTopology.over (Spec (.of ℂ)))),
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (StackOver.ofSlice (degreeStableMapProperty Y n β).fullsubcategory hG hS) := by
  obtain ⟨-, hft, -⟩ := HilbertGraph.homologicalDegreeComponent_algebraic.{0} Y n β
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
  obtain ⟨halg, A, -, hA⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff _).mp hft
  exact ⟨HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β,
    HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β,
    (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff _).mpr ⟨halg, A, hA⟩⟩

end HodgeAtoms.Stack
