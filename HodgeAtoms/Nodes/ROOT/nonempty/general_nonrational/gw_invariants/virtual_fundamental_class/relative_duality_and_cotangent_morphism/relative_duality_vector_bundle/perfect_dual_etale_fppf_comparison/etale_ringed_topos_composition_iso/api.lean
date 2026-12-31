module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {X Y Z : StackInGroupoids.{u}}

/-- The inverse-image part of `etaleRingedToposCompositionIso` is the composition
geometric inverse-image isomorphism: its `alpha` is
`etaleCompositionGeometricInverseImageIso`. -/
theorem etaleRingedToposCompositionIso_toGeometricIso_alpha
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    (etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso.alpha =
      etaleCompositionGeometricInverseImageIso f g hX hY hZ := by
  rfl

/-- The geometric part of `etaleRingedToposCompositionIso` is the geometric isomorphism
built from the composition inverse-image isomorphism (so its `beta` is the adjoint
conjugate of `etaleCompositionGeometricInverseImageIso`). -/
theorem etaleRingedToposCompositionIso_toGeometricIso
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) :
    (etaleRingedToposCompositionIso f g hX hY hZ).toGeometricIso =
      Sheaf.RingedToposMorphism.geometricIsoFromInverseImage
        (etaleCompositionGeometricInverseImageIso f g hX hY hZ) := by
  rfl

end HodgeAtoms.Stack
