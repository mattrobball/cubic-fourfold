module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_representable_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_pullback_space_rep
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Base change of an affine scheme map is represented by the affine projection. -/
theorem schemeStackMap_affineOverTest {T U : Scheme.{u}} (f : T ⟶ U) [IsAffineHom f] :
    IsRepresentableWith affineOverTest (schemeStackMap f) := by
  refine ⟨(schemeStack T).isGroupoid, (schemeStack U).isGroupoid, fun W w => ?_⟩
  rw [← schemeStackMap_preimage_homOfStrongTrans (W := W) (S := U) w]
  obtain ⟨R, e, he⟩ := spaceRep_schemePullback f
    (yoneda.preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj U) w))
  refine ⟨R, _, e, ?_⟩
  rw [he]
  exact Stacks.AlgebraicGeometry.IsAffineHom.pullback_snd f _

end HodgeAtoms.Stack
