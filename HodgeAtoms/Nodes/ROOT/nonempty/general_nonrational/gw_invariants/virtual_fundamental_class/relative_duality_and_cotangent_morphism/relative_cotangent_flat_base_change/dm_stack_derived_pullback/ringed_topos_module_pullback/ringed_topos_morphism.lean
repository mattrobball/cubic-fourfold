module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_direct_image_identification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.left_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.right_unitor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
universe w

section

namespace CategoryTheory.Sheaf.RingedToposMorphism

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- The inverse-image projection and Mathlib conjugate projection of the
canonical geometric isomorphism are exactly the prescribed values. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image.support1"]
theorem geometricIsoFromInverseImage_projections
    {f g : GeometricMorphism J K} (a : f.L ≅ g.L) :
    (geometricIsoFromInverseImage a).alpha = a ∧
      (geometricIsoFromInverseImage a).beta =
        conjugateIsoEquiv f.adj g.adj a.symm := by
  constructor <;> rfl

/-- The inverse-image projection of the right unitor is the canonical functor
right unitor, with the direct-image projection its adjoint conjugate. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image.support2"]
theorem rightUnitor_projections
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S) :
    (rightUnitor f).toGeometricIso.alpha = Functor.rightUnitor f.geometric.L ∧
      (rightUnitor f).toGeometricIso.beta =
        conjugateIsoEquiv
          (GeometricMorphism.comp f.geometric (GeometricMorphism.id K)).adj
          f.geometric.adj (Functor.rightUnitor f.geometric.L).symm := by
  constructor <;> rfl

/-- The identity two-morphism has the actual identity inverse-image
isomorphism and its adjoint conjugate as its two geometric projections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image.support3"]
theorem twoMorphismIdentity_projections
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f : RingedToposMorphism R S) :
    (Iso.refl f).toGeometricIso.alpha = CategoryTheory.Iso.refl f.geometric.L ∧
      (Iso.refl f).toGeometricIso.beta =
        conjugateIsoEquiv f.geometric.adj f.geometric.adj
          (CategoryTheory.Iso.refl f.geometric.L).symm := by
  constructor <;> rfl

end CategoryTheory.Sheaf.RingedToposMorphism

end

section

namespace CategoryTheory.Sheaf

/-- The complete ringed-topos morphism construction and its operations. The
single ringed-pair type and each operation are reused, not modeled a second time.
The proof obligations attached to the canonical operations are separate Prop nodes. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism"]
noncomputable def ringedToposMorphismCalculus :=
  (@RingedToposMorphism.{w},
   @ringedInverseImage.{w}, @ringedDirectImage.{w},
   @RingedToposMorphism.underlyingInverseImageIdentification.{w},
   @RingedToposMorphism.inverseImageIdentityComparison.{w},
   @RingedToposMorphism.inverseImageCompositionComparison.{w},
   @RingedToposMorphism.inverseImageTwoMorphismComparison.{w},
   @RingedToposMorphism.underlyingDirectImageIdentification.{w},
   @RingedToposMorphism.ringedInverseDirectAdjunction.{w},
   @RingedToposMorphism.id.{w}, @RingedToposMorphism.comp.{w},
   @RingedToposMorphism.Iso.{w},
   @RingedToposMorphism.Iso.refl.{w}, @RingedToposMorphism.Iso.trans.{w},
   @RingedToposMorphism.leftUnitor.{w}, @RingedToposMorphism.rightUnitor.{w},
   @RingedToposMorphism.associator.{w})

end CategoryTheory.Sheaf

end

end
