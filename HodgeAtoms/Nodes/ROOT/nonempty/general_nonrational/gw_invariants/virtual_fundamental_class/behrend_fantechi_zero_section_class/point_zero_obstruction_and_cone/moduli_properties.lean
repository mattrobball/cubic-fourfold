module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component_public.homologicalDegreeComponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The stack of stable maps of a fixed class to a smooth projective complex variety, built from the
chosen data of the homological degree component, has a quasi-compact space of points and a
quasi-compact and quasi-separated diagonal, and is separated and of finite type. -/
@[blueprint "stable_map_degree_component_stack_properties"]
theorem stableMapDegreeComponent_properties (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let component := HilbertGraph.homologicalDegreeComponent.{0} Y n β
    let X := StackOver.ofSlice (degreeStableMapProperty Y n β).fullsubcategory
      component.choose component.choose_spec.choose
    CompactSpace (StackPoints X.X) ∧
      dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X := by
  intro component X
  have hdiag := component.choose_spec.choose_spec.2.2.1
  obtain ⟨_, halg, hft, _, hsep, _⟩ := stableMapDMRealization_properties.{0} Y n β
  have hcpt : CompactSpace (StackPoints X.X) :=
    (((finite_type_atlas_criterion X halg).2 inferInstance inferInstance).1 hft).2
  exact ⟨hcpt, hdiag, hsep, hft⟩

end HodgeAtoms.Stack
