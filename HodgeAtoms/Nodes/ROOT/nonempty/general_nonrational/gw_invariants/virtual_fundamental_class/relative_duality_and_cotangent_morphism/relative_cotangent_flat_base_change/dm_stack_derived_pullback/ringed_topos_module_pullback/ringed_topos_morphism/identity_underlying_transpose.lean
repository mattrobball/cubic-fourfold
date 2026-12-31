module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.underlying_inverse_image_identification.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.sheaf_comm_ring_object_comparison.api

/-!
# The identity ringed topos morphism on underlying sheaves of sets
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf CartesianMonoidalCategory

universe w

namespace CategoryTheory.Sheaf.RingedToposMorphism

variable {C : Type w} [Category.{w} C] {J : GrothendieckTopology C}

/-- On underlying sheaves of sets, the comparison of the inverse image along the identity with the
identity is the identity map. -/
private theorem inverseImageIdentityComparison_underlying (R : Sheaf J CommRingCat.{w}) :
    let : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let E := sheafCommRingEquivCommRingObj.{w, w} J
    (E.functor.map ((inverseImageIdentityComparison J).hom.app R)).hom =
      𝟙 (E.functor.obj R).X := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let E := sheafCommRingEquivCommRingObj.{w, w} J
  change (E.functor.map ((inverseImageIdentityComparison J).hom.app R)).hom = 𝟙 _
  have h := inverseImageIdentityComparison_hom_app J R
  refine (congrArg (fun m => (E.functor.map m).hom) h).trans ?_
  ext V x
  rfl

/-- The map of sheaves of sets which corresponds by adjunction to the structure map of the identity
morphism of a ringed topos is the identity. -/
@[blueprint "ringed_identity_underlying_transpose"]
theorem id_underlying_transpose (R : Sheaf J CommRingCat.{w}) :
    let : @BraidedCategory (Sheaf J (Type w)) _
        CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
      BraidedCategory.ofCartesianMonoidalCategory
    let U := (sheafCommRingEquivCommRingObj.{w, w} J).functor ⋙ CommRingObjCat.forget _
    (RingedToposMorphism.id R).geometric.adj.homEquiv (U.obj R) (U.obj R)
        ((underlyingInverseImageIdentification (RingedToposMorphism.id R).geometric).hom.app R ≫
          U.map (X := (ringedInverseImage (RingedToposMorphism.id R).geometric).obj R) (Y := R)
            (RingedToposMorphism.id R).structureMap) = 𝟙 (U.obj R) := by
  let : @BraidedCategory (Sheaf J (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let U := (sheafCommRingEquivCommRingObj.{w, w} J).functor ⋙ CommRingObjCat.forget _
  have h₁ := underlyingInverseImageIdentification_hom_app_id (GeometricMorphism.id J) R
  have h₂ := inverseImageIdentityComparison_underlying R
  refine (congrArg ((RingedToposMorphism.id R).geometric.adj.homEquiv (U.obj R) (U.obj R))
    ((congrArg₂ (fun a b => a ≫ b) h₁ h₂).trans (Category.id_comp _))).trans ?_
  first
    | (ext V x; rfl)
    | (erw [Adjunction.homEquiv_unit]; ext V x; rfl)

end CategoryTheory.Sheaf.RingedToposMorphism
