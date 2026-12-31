module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.base_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unit_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_chart_map_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_identity_descent_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_iso_naturality_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.val
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.dmEtaleDerivedPullbackLeftUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child5_public.totalPullbackTwoMorphismComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_alpha_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

theorem sqRightCompat : ∀ {X₁ X₂ S₁ S₂ : SchPseudofunctor.{0}}
    {f' : X₁ ⟶ S₁} {f'' : X₂ ⟶ S₂} {g' : X₂ ⟶ X₁} {h' : S₂ ⟶ S₁}
    {e' : g' ≫ f' ≅ f'' ≫ h'},
    (Bicategory.rightUnitor g') ▷ᵢ f' ≪≫ e' =
      ((Bicategory.associator g' (𝟙 X₁) f' ≪≫
        Bicategory.whiskerLeftIso g'
          ((Bicategory.leftUnitor f') ≪≫ (Bicategory.rightUnitor f').symm) ≪≫
        (Bicategory.associator g' f' (𝟙 S₁)).symm ≪≫
        Bicategory.whiskerRightIso e' (𝟙 S₁) ≪≫
        Bicategory.associator f'' h' (𝟙 S₁)) ≪≫
        Bicategory.whiskerLeftIso f'' (Bicategory.rightUnitor h')) := by
  intro X₁ X₂ S₁ S₂ f' f'' g' h' e'
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeft_comp, Category.assoc]
  have htri : (Bicategory.associator g' (𝟙 X₁) f').hom ≫ g' ◁ (Bicategory.leftUnitor f').hom =
      (Bicategory.rightUnitor g').hom ▷ f' := Bicategory.triangle g' f'
  rw [reassoc_of% htri]
  apply (cancel_epi ((Bicategory.rightUnitor g').hom ▷ f')).mpr
  have hρ1 : (g' ◁ (Bicategory.rightUnitor f').inv) ≫
        (Bicategory.associator g' f' (𝟙 S₁)).inv =
      (Bicategory.rightUnitor (g' ≫ f')).inv := by
    have h1 : (Bicategory.associator g' f' (𝟙 S₁)) ≪≫
          Bicategory.whiskerLeftIso g' (Bicategory.rightUnitor f') =
        Bicategory.rightUnitor (g' ≫ f') := by
      apply Iso.ext
      simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom]
      exact (Bicategory.rightUnitor_comp g' f').symm
    have h2 := congrArg Iso.inv h1
    simpa only [Iso.trans_inv, Iso.symm_inv, Bicategory.whiskerLeftIso_inv] using h2
  have hρ2 : (Bicategory.associator f'' h' (𝟙 S₁)).hom ≫ f'' ◁ (Bicategory.rightUnitor h').hom =
      (Bicategory.rightUnitor (f'' ≫ h')).hom :=
    (Bicategory.rightUnitor_comp f'' h').symm
  have hnat : (Bicategory.rightUnitor (g' ≫ f')).inv ≫ (e'.hom ▷ (𝟙 S₁)) =
      e'.hom ≫ (Bicategory.rightUnitor (f'' ≫ h')).inv := by
    have h := Bicategory.rightUnitor_naturality e'.hom
    apply (cancel_mono (Bicategory.rightUnitor (f'' ≫ h')).hom).mp
    calc ((Bicategory.rightUnitor (g' ≫ f')).inv ≫ (e'.hom ▷ (𝟙 S₁))) ≫
          (Bicategory.rightUnitor (f'' ≫ h')).hom =
        (Bicategory.rightUnitor (g' ≫ f')).inv ≫ ((e'.hom ▷ (𝟙 S₁)) ≫
          (Bicategory.rightUnitor (f'' ≫ h')).hom) := Category.assoc _ _ _
      _ = (Bicategory.rightUnitor (g' ≫ f')).inv ≫
          ((Bicategory.rightUnitor (g' ≫ f')).hom ≫ e'.hom) := by rw [h]
      _ = e'.hom := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (e'.hom ≫ (Bicategory.rightUnitor (f'' ≫ h')).inv) ≫
          (Bicategory.rightUnitor (f'' ≫ h')).hom := by
          rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% hρ1, reassoc_of% hnat, hρ2]
  simp only [Iso.inv_hom_id, Category.comp_id]

universe u

theorem sqLeftCompatGen : ∀ {𝓑 : Type (u + 2)} [Bicategory 𝓑]
    {X₁ X₂ S₁ S₂ : 𝓑} {f₁ : X₁ ⟶ S₁} {f₂ : X₂ ⟶ S₂} {g : X₂ ⟶ X₁} {h : S₂ ⟶ S₁}
    {e : g ≫ f₁ ≅ f₂ ≫ h},
    Bicategory.whiskerRightIso (Bicategory.leftUnitor g) f₁ ≪≫ e =
      ((Bicategory.associator (𝟙 X₂) g f₁) ≪≫ Bicategory.whiskerLeftIso (𝟙 X₂) e ≪≫
        (Bicategory.associator (𝟙 X₂) f₂ h).symm ≪≫
        Bicategory.whiskerRightIso
          ((Bicategory.leftUnitor f₂).trans (Bicategory.rightUnitor f₂).symm) h ≪≫
        Bicategory.associator f₂ (𝟙 S₂) h) ≪≫
      Bicategory.whiskerLeftIso f₂ (Bicategory.leftUnitor h) := by
  intro 𝓑 _ X₁ X₂ S₁ S₂ f₁ f₂ g h e
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.comp_whiskerRight, Category.assoc]
  have htri : (Bicategory.rightUnitor f₂).inv ▷ h ≫ (Bicategory.associator f₂ (𝟙 S₂) h).hom ≫ f₂ ◁ (Bicategory.leftUnitor h).hom = 𝟙 _ := by
    rw [Bicategory.triangle, ← Bicategory.comp_whiskerRight, Iso.inv_hom_id,
      Bicategory.id_whiskerRight]
  rw [htri, Category.comp_id, ← Bicategory.leftUnitor_comp f₂ h,
    Bicategory.leftUnitor_naturality, Bicategory.leftUnitor_comp g f₁, Category.assoc,
    Iso.hom_inv_id_assoc]

theorem sqLeftCompat : ∀ {X₁ X₂ S₁ S₂ : SchPseudofunctor.{0}}
    {f₁ : X₁ ⟶ S₁} {f₂ : X₂ ⟶ S₂} {g : X₂ ⟶ X₁} {h : S₂ ⟶ S₁}
    {e : g ≫ f₁ ≅ f₂ ≫ h},
    Bicategory.whiskerRightIso (Bicategory.leftUnitor g) f₁ ≪≫ e =
      ((Bicategory.associator (𝟙 X₂) g f₁) ≪≫ Bicategory.whiskerLeftIso (𝟙 X₂) e ≪≫
        (Bicategory.associator (𝟙 X₂) f₂ h).symm ≪≫
        Bicategory.whiskerRightIso
          ((Bicategory.leftUnitor f₂).trans (Bicategory.rightUnitor f₂).symm) h ≪≫
        Bicategory.associator f₂ (𝟙 S₂) h) ≪≫
      Bicategory.whiskerLeftIso f₂ (Bicategory.leftUnitor h) := sqLeftCompatGen


end HodgeAtoms.Stack
