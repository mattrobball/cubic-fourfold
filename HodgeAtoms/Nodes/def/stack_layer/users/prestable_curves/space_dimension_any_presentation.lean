module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_dimension_at_point
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.common_etale_presentation_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.space_dimension_any_presentation.etale_scheme_local_dimension
public import TauCeti.Topology.KrullDimension.Local

/-!
# The dimension of an algebraic space at a point is read on any étale presentation
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- If an algebraic space `X` has dimension `b` at `x ∈ |X|` (on some étale presentation), then
for every étale presentation `h_V ⟶ X` and every point `v ∈ V` over `x`, the local dimension of
`V` at `v` is `b`. -/
@[blueprint "def.stack_layer.users.prestable_curves.space_dimension_any_presentation"]
theorem spaceDimensionAnyPresentation
    {X : SchemePresheaf.{u}} (hX : IsAlgebraicSpace X)
    {x : Points X} {b : ℕ} (h_dim : HasSpaceDimensionAt X x b)
    (π : EtalePresentation X) (v : π.U)
    (hv : Points.map π.a (schemePoint π.U v) = x) :
    TauCeti.topologicalKrullDimAt _ v = ((b : ℕ∞) : WithBot ℕ∞) := by
  have _ := hX
  obtain ⟨π₀, u, hu, hdu⟩ := h_dim
  have hsame : Points.map π₀.a (schemePoint π₀.U u) =
      Points.map π.a (schemePoint π.U v) := hu.trans hv.symm
  obtain ⟨W, p, q, w, hp, hq, hpu, hqv⟩ :=
    commonEtalePresentationRefinement π₀ π u v hsame
  have hleft : TauCeti.topologicalKrullDimAt _ w = TauCeti.topologicalKrullDimAt _ u := by
    rw [← hpu]
    exact HodgeAtoms.SmoothArtin.etale_scheme_local_dimension W π₀.U p w
  have hright : TauCeti.topologicalKrullDimAt _ w = TauCeti.topologicalKrullDimAt _ v := by
    rw [← hqv]
    exact HodgeAtoms.SmoothArtin.etale_scheme_local_dimension W π.U q w
  calc
    TauCeti.topologicalKrullDimAt _ v = TauCeti.topologicalKrullDimAt _ w := hright.symm
    _ = TauCeti.topologicalKrullDimAt _ u := hleft
    _ = ((b : ℕ∞) : WithBot ℕ∞) := hdu

end HodgeAtoms.Stack
