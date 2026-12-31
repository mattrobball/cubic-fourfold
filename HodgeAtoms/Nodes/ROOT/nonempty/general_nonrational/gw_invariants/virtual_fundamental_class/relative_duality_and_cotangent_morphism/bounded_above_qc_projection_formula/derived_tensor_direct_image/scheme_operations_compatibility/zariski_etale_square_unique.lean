module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_iso_subsingleton_thin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The invertible ring-compatible 2-cell between the two composites of the Zariski–étale
square of a scheme morphism is unique. -/
@[blueprint "zariski_etale_square_unique"]
theorem zariskiEtaleSquare_subsingleton {X S : Scheme.{u}} (f : X ⟶ S) :
    let hX : IsDeligneMumford (schemeStack X) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hS : IsDeligneMumford (schemeStack S) :=
      algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)
    Subsingleton (RingedToposMorphism.Iso
      (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
        (etaleZariskiRingedToposMorphism X))
      (RingedToposMorphism.comp (etaleZariskiRingedToposMorphism S)
        (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX))) := by
  intro hX hS
  have : Quiver.IsThin (AsSmall.{u + 1} S.Opens) := fun U V =>
    ⟨fun a b => by
      cases a
      cases b
      exact congrArg ULift.up (Subsingleton.elim _ _)⟩
  have h := GeometricMorphism.iso_subsingleton_of_isThin
    (RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
      (etaleZariskiRingedToposMorphism X)).geometric
    (RingedToposMorphism.comp (etaleZariskiRingedToposMorphism S)
      (inducedEtaleRingedToposMorphism (schemeStackMap f) hS hX)).geometric
  exact ⟨fun a b => RingedToposMorphism.Iso.ext (h.elim _ _)⟩

end HodgeAtoms.SchemeEtaleZariski
