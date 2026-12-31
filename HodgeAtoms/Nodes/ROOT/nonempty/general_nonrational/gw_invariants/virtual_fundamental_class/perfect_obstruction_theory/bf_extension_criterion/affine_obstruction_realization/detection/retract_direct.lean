module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (schemeStack_isDeligneMumford _)
    (schemeStack_isDeligneMumford _)
set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

open scoped Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- A retraction of schemes makes the composite of the induced module direct images
naturally isomorphic to the identity functor. -/
@[blueprint "HodgeAtoms.Stack.affineObstruction_retract_direct"]
theorem affineObstruction_retract_direct {U W : Scheme.{u}} (i : U ⟶ W) (a : W ⟶ U)
    (h : i ≫ a = 𝟙 U) :
    Nonempty (moduleDirectImage (Morph i) ⋙ moduleDirectImage (Morph a) ≅ 𝟭 _) := by
  have hvcomp : (schemeStackMap i).vcomp (schemeStackMap a) =
      Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor := by
    have hcomp := schemeStackMap_comp_eq i a
    rw [h] at hcomp
    exact hcomp.symm.trans (strongTrans_eq_of_pt (P := yoneda.obj U) (fun _ _ => rfl))
  let hU : IsDeligneMumford (schemeStack U) := schemeStack_isDeligneMumford U
  let hW : IsDeligneMumford (schemeStack W) := schemeStack_isDeligneMumford W
  let e_comp : Sheaf.RingedToposMorphism.Iso
      (inducedEtaleRingedToposMorphism
        ((schemeStackMap i).vcomp (schemeStackMap a)) hU hU)
      ((Morph a).comp (Morph i)) :=
    etaleRingedToposCompositionIso (schemeStackMap a) (schemeStackMap i) hU hW hU
  let e_eq : Sheaf.RingedToposMorphism.Iso
      (inducedEtaleRingedToposMorphism
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) hU hU)
      (inducedEtaleRingedToposMorphism
        ((schemeStackMap i).vcomp (schemeStackMap a)) hU hU) :=
    etaleRingedToposTwoCellIso hU hU (eqToIso hvcomp.symm)
  let e_id : Sheaf.RingedToposMorphism.Iso
      (inducedEtaleRingedToposMorphism
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) hU hU)
      (Sheaf.RingedToposMorphism.id (Struct U)) :=
    etaleRingedToposIdentityIso (schemeStack U) hU
  refine ⟨moduleDirectImageCompIso (Morph a) (Morph i) ≪≫
    moduleDirectImageTwoIso e_comp ≪≫
    moduleDirectImageTwoIso e_eq ≪≫
    (moduleDirectImageTwoIso e_id).symm ≪≫
    moduleDirectImageIdIso (Struct U)⟩

end HodgeAtoms.Stack

