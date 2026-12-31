module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.stable_degree_property

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- A marked map satisfies the fixed-degree stable-map property exactly when it has the
specified degree and is stable. -/
theorem markedStableMapDegreeObjectProperty_prop_iff
    {Y : Scheme.{0}} {sY : Y ⟶ Spec (.of ℂ)} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY))}
    {T : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ}
    {ξ : (markedMapSlicePseudofunctor sY n).obj T} :
    (markedStableMapDegreeObjectProperty sY n β).prop T ξ ↔
      (markedMapDegreeObjectProperty sY n β).prop T ξ ∧ (stableMapObjectProperty sY n).prop T ξ :=
  ⟨fun h => ⟨h.degree, h.stable⟩, fun h => IsMarkedStableMapOfDegree.mk h.1 h.2⟩

/-- The stable degree property is the pointwise meet of the two given object properties. -/
theorem markedStableMapDegreeObjectProperty_eq {Y : Scheme.{0}}
    (sY : Y ⟶ Spec (.of ℂ)) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk sY))) :
    markedStableMapDegreeObjectProperty sY n β =
      ⟨fun T => (markedMapDegreeObjectProperty sY n β).prop T ⊓
        (stableMapObjectProperty sY n).prop T⟩ := by
  change Pseudofunctor.ObjectProperty.mk _ = Pseudofunctor.ObjectProperty.mk _
  congr 1
  funext T ξ
  exact propext markedStableMapDegreeObjectProperty_prop_iff

end HodgeAtoms.Stack
