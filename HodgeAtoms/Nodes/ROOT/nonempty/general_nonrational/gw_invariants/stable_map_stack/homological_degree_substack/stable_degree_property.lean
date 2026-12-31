module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- Membership in the locus of stable genus-zero marked maps of homological degree β. -/
structure IsMarkedStableMapOfDegree {Y : Scheme.{0}}
    (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk sY)))
    (T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ)
    (ξ : (markedMapSlicePseudofunctor sY n).obj T) : Prop where
  /-- The descended degree-β open is the whole base. -/
  degree : (markedMapDegreeObjectProperty sY n β).prop T ξ
  /-- The underlying prestable map is stable. -/
  stable : (stableMapObjectProperty sY n).prop T ξ

/-- The native pseudofunctor object property of `IsMarkedStableMapOfDegree`.
The name is transparent so the indexed fibres can use the named membership constructor. -/
@[blueprint "HodgeAtoms.Stack.markedStableMapDegreeObjectProperty"]
abbrev markedStableMapDegreeObjectProperty {Y : Scheme.{0}}
    (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk sY))) :
    (markedMapSlicePseudofunctor sY n).ObjectProperty where
  prop T ξ := IsMarkedStableMapOfDegree sY n β T ξ

end HodgeAtoms.Stack
