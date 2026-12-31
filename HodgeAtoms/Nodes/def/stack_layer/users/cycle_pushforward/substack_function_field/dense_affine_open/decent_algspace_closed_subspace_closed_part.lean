module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.algspace_closed_immersion_points_homeomorph_image
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.algspace_closed_subspace_points_range
import TauCeti.Topology.Homeomorph.SetCongr

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Every closed subset of the point space of an algebraic space is itself the point space of a
closed subspace. -/
@[blueprint "decent_algspace_closed_subspace_closed_part"]
theorem decentAlgSpace_closedSubspace_closedPart
    {M : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (T : Set (Points M.obj)) (hT : IsClosed T) :
    ∃ (Z : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}) (i : Z.obj ⟶ M.obj),
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion i ∧
      ∃ e : Points Z.obj ≃ₜ T,
        ∀ z, ((e z : T) : Points M.obj) = Points.map i z := by
  obtain ⟨Z, i, hi, hRange⟩ :=
    algSpace_closedSubspace_pointsRange T hT
  obtain ⟨eRange, heRange⟩ :=
    closedImmersionPoints_homeomorphRange i hi
  refine ⟨Z, i, hi, eRange.trans (Homeomorph.setCongr hRange), ?_⟩
  intro z
  simpa only [Homeomorph.trans_apply, Homeomorph.setCongr_apply] using heRange z

end HodgeAtoms.Stack
