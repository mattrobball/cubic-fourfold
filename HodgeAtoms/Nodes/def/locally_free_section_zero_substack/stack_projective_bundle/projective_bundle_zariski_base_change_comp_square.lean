module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_induced_etale_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.scheme_curve_index_comparison_public.curveIndexDirectImageCommShift.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_induced_etale_comp_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_iso_subsingleton_thin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso_eq_transport

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Existence of the whiskered ring-compatible 2-cells for the two factor
squares, from the naturality part of the pullback coherence. -/
@[blueprint "projective_bundle_zariski_base_change_comp_square_paste_exists"]
theorem projectiveBundleZariskiBaseChange_comp_square_paste_exists {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (sq_f : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))
    (sq_g : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)))) :
    ∃ c2 c5, c2.toGeometricIso.alpha = Functor.isoWhiskerLeft (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.L sq_f.toGeometricIso.alpha ∧ ((Sheaf.modulePullbackTwoIso.{u + 1} c2) ≪≫ (Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))) = (Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀))) ≪≫ (Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} g)) (Sheaf.modulePullbackTwoIso.{u + 1} sq_f))) ∧ c5.toGeometricIso.alpha = Functor.isoWhiskerRight sq_g.toGeometricIso.alpha (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)).geometric.L ∧ ((Sheaf.modulePullbackTwoIso.{u + 1} c5) ≪≫ (Sheaf.modulePullbackCompIso.{u + 1} (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁))) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))) = (Sheaf.modulePullbackCompIso.{u + 1} (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))) ≪≫ (Functor.isoWhiskerRight (Sheaf.modulePullbackTwoIso.{u + 1} sq_g) (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))) := by
  have hCoh := Sheaf.modulePullback_coherence.{u + 1}
  obtain ⟨-, -, -, -, hNatC⟩ := hCoh
  obtain ⟨c2, ha2, hc2⟩ := (hNatC (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀))
    (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))).2 sq_f
  obtain ⟨c5, ha5, hc5⟩ := (hNatC (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁))
    (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁))) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))).1 sq_g
  exact ⟨c2, c5, ha2, hc2, ha5, hc5⟩

/-- Left pasting step for the module pullback squares: the horizontal paste of the
pullback squares for `f` and `g` at a module is the displayed chain through the
whiskered comparison data. -/
@[blueprint "projective_bundle_zariski_base_change_comp_square_paste"]
theorem projectiveBundleZariskiBaseChange_comp_square_paste {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (sq_f : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))
    (sq_g : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁))))
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T₂).1)) :
    ∃ c2 c5, c2.toGeometricIso.alpha = Functor.isoWhiskerLeft (zariskiLiftedRingedToposMorphism.{u, u + 1} g).geometric.L sq_f.toGeometricIso.alpha ∧ ((Sheaf.modulePullbackTwoIso.{u + 1} c2) ≪≫ (Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))) = (Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀))) ≪≫ (Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} g)) (Sheaf.modulePullbackTwoIso.{u + 1} sq_f))) ∧ c5.toGeometricIso.alpha = Functor.isoWhiskerRight sq_g.toGeometricIso.alpha (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)).geometric.L ∧ ((Sheaf.modulePullbackTwoIso.{u + 1} c5) ≪≫ (Sheaf.modulePullbackCompIso.{u + 1} (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁))) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))) = (Sheaf.modulePullbackCompIso.{u + 1} (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))) ≪≫ (Functor.isoWhiskerRight (Sheaf.modulePullbackTwoIso.{u + 1} sq_g) (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))) ∧ ((Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} g))
        (schemeCurveIndexPullbackSquare f sq_f)) ≪≫
      (Functor.isoWhiskerRight (schemeCurveIndexPullbackSquare g sq_g)
        (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).hom.app M =
    (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀)).map (((Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f))).inv.app M) ≫
      ((Sheaf.modulePullbackCompIso.{u + 1} (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (etaleZariskiRingedToposMorphism T₀))).inv.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} (Sheaf.RingedToposMorphism.associator (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀)))).hom.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} c2)).hom.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} (Sheaf.RingedToposMorphism.associator (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).inv.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} c5)).hom.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} (Sheaf.RingedToposMorphism.associator (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).hom.app M ≫
      ((Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T₂) (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).hom.app M ≫
      ((Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂)) (Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).hom.app M := by
  obtain ⟨c2, c5, ha2, hc2, ha5, hc5⟩ :=
    projectiveBundleZariskiBaseChange_comp_square_paste_exists f g sq_f sq_g
  refine ⟨c2, c5, ha2, hc2, ha5, hc5, ?_⟩
  rw [schemeCurveIndexPullbackSquare_eq f sq_f, schemeCurveIndexPullbackSquare_eq g sq_g]
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_trans,
    Functor.isoWhiskerRight_trans, ← Functor.isoWhiskerLeft_symm, ← Functor.isoWhiskerRight_symm,
    Iso.symm_hom]
  rw [Sheaf.modulePullbackCompWhiskerLeft_inv_app (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀) M,
    Sheaf.modulePullbackTwoWhiskerLeft_app (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))) sq_f c2 hc2 M,
    Sheaf.modulePullbackCompWhiskerLeft_app (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)) M,
    Sheaf.modulePullbackTwoWhiskerRight_app
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁)) (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁))) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))
      sq_g c5 hc5 M,
    Sheaf.modulePullbackCompWhiskerRight_app (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)) M]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc,
    Iso.hom_inv_id_app, Iso.inv_hom_id_app, Category.comp_id, Category.id_comp,
    ← Functor.map_comp, ← Functor.map_comp_assoc, CategoryTheory.Functor.map_id, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Functor.comp_obj]

/-- The identity ringed etale 2-cell of the composite scheme morphism, transported
along the equality of the scheme-stack map of the composite with the vertical
composite of the scheme-stack maps. -/
@[blueprint "projective_bundle_zariski_base_change_comp_square_etale_trans_step"]
abbrev projectiveBundleZariskiBaseChange_comp_square_etaleTransStep {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) :
    Sheaf.RingedToposMorphism.Iso (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) (inducedEtaleRingedToposMorphism ((schemeStackMap f).vcomp (schemeStackMap g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) :=
  (congrArg (fun m => inducedEtaleRingedToposMorphism m (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) (schemeStackMap_comp_eq f g)) ▸ Sheaf.RingedToposMorphism.Iso.refl (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))

/-- The ringed etale composition 2-cell for a composite scheme morphism,
transported from the identity along the equality of the scheme-stack map of the
composite with the vertical composite of the scheme-stack maps. -/
@[blueprint "projective_bundle_zariski_base_change_comp_square_etale_trans"]
abbrev projectiveBundleZariskiBaseChange_comp_square_etaleTransIso {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) :
    Sheaf.RingedToposMorphism.Iso (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))) :=
  (projectiveBundleZariskiBaseChange_comp_square_etaleTransStep f g).trans (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))

/-- The two-morphism comparison of the transported identity etale 2-cell is the
equality comparison of the module pullbacks. -/
@[blueprint "projective_bundle_zariski_base_change_comp_square_etale_trans_step_two"]
theorem projectiveBundleZariskiBaseChange_comp_square_etaleTransStep_two {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) :
    Sheaf.modulePullbackTwoIso.{u + 1} (projectiveBundleZariskiBaseChange_comp_square_etaleTransStep f g) =
      eqToIso (congrArg (Sheaf.modulePullback.{u + 1} _ _) (congrArg (fun m => inducedEtaleRingedToposMorphism m (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) (schemeStackMap_comp_eq f g))) := by
  apply Sheaf.modulePullbackTwoIso_eq_transport.{u + 1}
  exact congrArg (fun m => inducedEtaleRingedToposMorphism m (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) (schemeStackMap_comp_eq f g)

/-- The two-morphism comparison of the transported etale composition 2-cell is
the equality comparison followed by the etale composition comparison. -/
@[blueprint "projective_bundle_zariski_base_change_comp_square_etale_two"]
theorem projectiveBundleZariskiBaseChange_comp_square_etaleTwo {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂) :
    Sheaf.modulePullbackTwoIso.{u + 1} (projectiveBundleZariskiBaseChange_comp_square_etaleTransIso f g) =
      eqToIso (congrArg (fun k => Sheaf.modulePullback.{u + 1} _ _ k) (congrArg (fun m => inducedEtaleRingedToposMorphism m (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) (schemeStackMap_comp_eq f g))) ≪≫
        Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)) := by
  have h1 : Sheaf.modulePullbackTwoIso.{u + 1}
        ((projectiveBundleZariskiBaseChange_comp_square_etaleTransStep f g).trans
          (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))) =
      Sheaf.modulePullbackTwoIso.{u + 1} (projectiveBundleZariskiBaseChange_comp_square_etaleTransStep f g) ≪≫
        Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)) :=
    Sheaf.modulePullbackTwoIso_trans (projectiveBundleZariskiBaseChange_comp_square_etaleTransStep f g)
      (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))
  have h2 := projectiveBundleZariskiBaseChange_comp_square_etaleTransStep_two f g
  calc Sheaf.modulePullbackTwoIso.{u + 1} (projectiveBundleZariskiBaseChange_comp_square_etaleTransIso f g) =
        Sheaf.modulePullbackTwoIso.{u + 1} (projectiveBundleZariskiBaseChange_comp_square_etaleTransStep f g) ≪≫
          Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)) := h1
    _ = eqToIso (congrArg (fun k => Sheaf.modulePullback.{u + 1} _ _ k) (congrArg (fun m => inducedEtaleRingedToposMorphism m (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) (schemeStackMap_comp_eq f g))) ≪≫
          Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)) := by rw [h2]

/-- Existence of the whiskered ring-compatible 2-cells for the inverted
composite 2-cell and the etale composition 2-cell, from the naturality part of
the pullback coherence. -/
@[blueprint "projective_bundle_zariski_base_change_comp_square_transport_exists"]
theorem projectiveBundleZariskiBaseChange_comp_square_transport_exists {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (z : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f))) 
    (e : Sheaf.RingedToposMorphism.Iso (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))) :
    ∃ cZ cL, cZ.toGeometricIso.alpha = Functor.isoWhiskerRight (ringedToposIsoSymm z).toGeometricIso.alpha (etaleZariskiRingedToposMorphism T₀).geometric.L ∧ ((Sheaf.modulePullbackTwoIso.{u + 1} cZ) ≪≫ (Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)) (etaleZariskiRingedToposMorphism T₀)) = (Sheaf.modulePullbackCompIso.{u + 1} (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (etaleZariskiRingedToposMorphism T₀)) ≪≫ (Functor.isoWhiskerRight (Sheaf.modulePullbackTwoIso.{u + 1} (ringedToposIsoSymm z)) (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀)))) ∧ cL.toGeometricIso.alpha = Functor.isoWhiskerLeft (etaleZariskiRingedToposMorphism T₂).geometric.L e.toGeometricIso.alpha ∧ ((Sheaf.modulePullbackTwoIso.{u + 1} cL) ≪≫ (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T₂) (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))) = (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))) ≪≫ (Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂)) (Sheaf.modulePullbackTwoIso.{u + 1} e))) := by
  have hCoh := Sheaf.modulePullback_coherence.{u + 1}
  obtain ⟨-, -, -, -, hNatC⟩ := hCoh
  obtain ⟨cZ, haZ, hcZ⟩ := (hNatC (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)) (etaleZariskiRingedToposMorphism T₀) (etaleZariskiRingedToposMorphism T₀)).1
    (ringedToposIsoSymm z)
  obtain ⟨cL, haL, hcL⟩ := (hNatC (etaleZariskiRingedToposMorphism T₂) (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))
    (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))).2 e
  exact ⟨cZ, cL, haZ, hcZ, haL, hcL⟩

/-- Right pasting step for the module pullback squares: the transport chain through
the whiskered comparison data equals the transported pullback square for the
composite. -/
@[blueprint "projective_bundle_zariski_base_change_comp_square_transport"]
theorem projectiveBundleZariskiBaseChange_comp_square_transport {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (z : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
    (sq_fg : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)) (etaleZariskiRingedToposMorphism T₀))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))))
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T₂).1)) :
    ∃ cZ cL, cZ.toGeometricIso.alpha = Functor.isoWhiskerRight (ringedToposIsoSymm z).toGeometricIso.alpha (etaleZariskiRingedToposMorphism T₀).geometric.L ∧ ((Sheaf.modulePullbackTwoIso.{u + 1} cZ) ≪≫ (Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)) (etaleZariskiRingedToposMorphism T₀)) = (Sheaf.modulePullbackCompIso.{u + 1} (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (etaleZariskiRingedToposMorphism T₀)) ≪≫ (Functor.isoWhiskerRight (Sheaf.modulePullbackTwoIso.{u + 1} (ringedToposIsoSymm z)) (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀)))) ∧ cL.toGeometricIso.alpha = Functor.isoWhiskerLeft (etaleZariskiRingedToposMorphism T₂).geometric.L (projectiveBundleZariskiBaseChange_comp_square_etaleTransIso f g).toGeometricIso.alpha ∧ ((Sheaf.modulePullbackTwoIso.{u + 1} cL) ≪≫ (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T₂) (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))) = (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))) ≪≫ (Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂)) (Sheaf.modulePullbackTwoIso.{u + 1} (projectiveBundleZariskiBaseChange_comp_square_etaleTransIso f g)))) ∧ (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀)).map (((Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f))).inv.app M) ≫
    ((Sheaf.modulePullbackCompIso.{u + 1} (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (etaleZariskiRingedToposMorphism T₀))).inv.app M ≫
    ((Sheaf.modulePullbackTwoIso.{u + 1} cZ)).hom.app M ≫
    ((Sheaf.modulePullbackTwoIso.{u + 1} sq_fg)).hom.app M ≫
    ((Sheaf.modulePullbackTwoIso.{u + 1} cL)).hom.app M ≫
    ((Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T₂) (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).hom.app M ≫
    ((Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂)) (Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).hom.app M =
    ((Functor.isoWhiskerRight
          ((Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f))).symm
          (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀))) ≪≫
      (Functor.isoWhiskerRight ((Sheaf.modulePullbackTwoIso.{u + 1} z)).symm
        (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀))) ≪≫
      (schemeCurveIndexPullbackSquare (f ≫ g) sq_fg) ≪≫
      (Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂))
        (projectiveBundleInducedEtaleCompIso f g))).hom.app M := by
  obtain ⟨cZ, cL, haZ, hcZ, haL, hcL⟩ :=
    projectiveBundleZariskiBaseChange_comp_square_transport_exists f g z (projectiveBundleZariskiBaseChange_comp_square_etaleTransIso f g)
  refine ⟨cZ, cL, haZ, hcZ, haL, hcL, ?_⟩
  rw [schemeCurveIndexPullbackSquare_eq (f ≫ g) sq_fg, projectiveBundleInducedEtaleCompIso_def f g]
  have hSub : ∀ {D : Type (u + 1)} [Category.{u + 1} D] {K : GrothendieckTopology D}
      {S : Sheaf K CommRingCat.{u + 1}}
      {X Y : Sheaf.RingedToposMorphism (zariskiLiftedCommRingSheaf.{u, u + 1} T₂).1 S},
      Subsingleton (Sheaf.RingedToposMorphism.Iso X Y) := by
    intro D _ K S X Y
    have : Quiver.IsThin (AsSmall.{u + 1} T₂.Opens) := fun U V =>
      ⟨fun a b => by
        cases a
        cases b
        exact congrArg ULift.up (Subsingleton.elim _ _)⟩
    have h := GeometricMorphism.iso_subsingleton_of_isThin X.geometric Y.geometric
    exact ⟨fun a b => Sheaf.RingedToposMorphism.Iso.ext (h.elim _ _)⟩
  have hDZ' : ∀ M : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T₂).1),
      (Functor.isoWhiskerRight (Sheaf.modulePullbackTwoIso.{u + 1} z)
        (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀))).inv.app M =
      (Sheaf.modulePullbackCompIso.{u + 1}
          (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (etaleZariskiRingedToposMorphism T₀)).inv.app M ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} cZ).hom.app M ≫
        (Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)) (etaleZariskiRingedToposMorphism T₀)).hom.app M := by
    intro M
    have h1 := Sheaf.modulePullbackTwoWhiskerRight_app
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)) (etaleZariskiRingedToposMorphism T₀) (ringedToposIsoSymm z) cZ hcZ M
    have h2 := congrArg (fun i => i.hom.app M)
      (Sheaf.modulePullbackTwoIso_ringedToposIsoSymm.{u + 1} z)
    simp only [Iso.symm_hom] at h2
    simp only [Functor.isoWhiskerRight_hom, Functor.whiskerRight_app] at h1
    rw [h2] at h1
    simp only [Functor.isoWhiskerRight_inv, Functor.whiskerRight_app]
    exact h1
  have hDL' : ∀ M : SheafOfModules.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T₂).1),
      (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))).hom.app M ≫
        (Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂))
          (eqToIso (congrArg (fun k => Sheaf.modulePullback.{u + 1} _ _ k)
            (congrArg (fun m => inducedEtaleRingedToposMorphism m (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) (schemeStackMap_comp_eq f g))))).hom.app M ≫
        (Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂))
          (Sheaf.modulePullbackTwoIso.{u + 1}
            (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f)
              (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)
              (schemeStack_isDeligneMumford T₀)))).hom.app M =
      (Sheaf.modulePullbackTwoIso.{u + 1} cL).hom.app M ≫
        (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T₂)
          (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))).hom.app M := by
    intro M
    have h1 := Sheaf.modulePullbackCompTwoWhiskerLeft_app (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))
      (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))) (projectiveBundleZariskiBaseChange_comp_square_etaleTransIso f g) cL hcL M
    have h2 : (Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂))
          (Sheaf.modulePullbackTwoIso.{u + 1} (projectiveBundleZariskiBaseChange_comp_square_etaleTransIso f g))).hom.app M =
        (Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂))
          (eqToIso (congrArg (fun k => Sheaf.modulePullback.{u + 1} _ _ k)
            (congrArg (fun m => inducedEtaleRingedToposMorphism m (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀)) (schemeStackMap_comp_eq f g))))).hom.app M ≫
        (Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂))
          (Sheaf.modulePullbackTwoIso.{u + 1}
            (etaleRingedToposCompositionIso (schemeStackMap g) (schemeStackMap f)
              (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)
              (schemeStack_isDeligneMumford T₀)))).hom.app M := by
      rw [projectiveBundleZariskiBaseChange_comp_square_etaleTwo f g]
      simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
        Functor.whiskerLeft_app]
    rw [h2] at h1
    exact h1
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_trans,
    Functor.isoWhiskerRight_trans, ← Functor.isoWhiskerLeft_symm, ← Functor.isoWhiskerRight_symm,
    Iso.symm_hom]
  have heqIso : eqToIso (congrArg (fun m => Sheaf.modulePullback.{u + 1} _ _
        (inducedEtaleRingedToposMorphism m (schemeStack_isDeligneMumford T₂)
          (schemeStack_isDeligneMumford T₀))) (schemeStackMap_comp_eq f g)) =
      eqToIso (congrArg (fun k => Sheaf.modulePullback.{u + 1} _ _ k)
        (congrArg (fun m => inducedEtaleRingedToposMorphism m
          (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))
          (schemeStackMap_comp_eq f g))) := rfl
  rw [heqIso]
  slice_rhs 5 7 => rw [hDL' M]
  slice_rhs 2 2 => rw [hDZ' M]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc,
    Iso.hom_inv_id_app, Iso.inv_hom_id_app, Category.comp_id, Category.id_comp,
    ← Functor.map_comp, Functor.map_comp_assoc, Functor.map_id, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Functor.comp_obj]

/-- Two-morphism chain comparison for the pasting law: the chain of
two-morphism comparisons through the associators and the whiskerings `c2` and
`c5` equals the chain through `cZ`, the composite square 2-cell, and `cL`, by
uniqueness of ringed 2-morphisms into the Zariski site of the final scheme. -/
@[blueprint "projective_bundle_zariski_base_change_comp_square_twochain"]
theorem projectiveBundleZariskiBaseChange_comp_square_twochain {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (z : Sheaf.RingedToposMorphism.Iso (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)) (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
    (sq_fg : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)) (etaleZariskiRingedToposMorphism T₀)) (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))))
    (c2 : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀))) (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))))
    (c5 : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))) (Sheaf.RingedToposMorphism.comp (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁))) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))
    (cZ : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (etaleZariskiRingedToposMorphism T₀)) (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)) (etaleZariskiRingedToposMorphism T₀)))
    (cL : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))) (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))))
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T₂).1)) :
      (Sheaf.modulePullbackTwoIso.{u + 1}
          (Sheaf.RingedToposMorphism.associator (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀))).hom.app M ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} c2).hom.app M ≫
        (Sheaf.modulePullbackTwoIso.{u + 1}
          (Sheaf.RingedToposMorphism.associator (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))).inv.app M ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} c5).hom.app M ≫
        (Sheaf.modulePullbackTwoIso.{u + 1}
          (Sheaf.RingedToposMorphism.associator (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))).hom.app M =
      (Sheaf.modulePullbackTwoIso.{u + 1} cZ).hom.app M ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} sq_fg).hom.app M ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} cL).hom.app M := by
  have hSub : ∀ {D : Type (u + 1)} [Category.{u + 1} D] {K : GrothendieckTopology D}
      {S : Sheaf K CommRingCat.{u + 1}}
      {X Y : Sheaf.RingedToposMorphism (zariskiLiftedCommRingSheaf.{u, u + 1} T₂).1 S},
      Subsingleton (Sheaf.RingedToposMorphism.Iso X Y) := by
    intro D _ K S X Y
    have : Quiver.IsThin (AsSmall.{u + 1} T₂.Opens) := fun U V =>
      ⟨fun a b => by
        cases a
        cases b
        exact congrArg ULift.up (Subsingleton.elim _ _)⟩
    have h := GeometricMorphism.iso_subsingleton_of_isThin X.geometric Y.geometric
    exact ⟨fun a b => Sheaf.RingedToposMorphism.Iso.ext (h.elim _ _)⟩
  have hCoh := Sheaf.modulePullback_coherence.{u + 1}
  obtain ⟨-, hTransC, -, -, -⟩ := hCoh
  haveI : Subsingleton (Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (etaleZariskiRingedToposMorphism T₀))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂)
        (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))) := hSub
  have hW : (Sheaf.RingedToposMorphism.associator (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀)).trans
        (c2.trans ((ringedToposIsoSymm
          (Sheaf.RingedToposMorphism.associator (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))).trans
          (c5.trans (Sheaf.RingedToposMorphism.associator (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))))) =
      cZ.trans (sq_fg.trans cL) := Subsingleton.elim _ _
  have h := congrArg
    (fun i => (Sheaf.modulePullbackTwoIso.{u + 1} i).hom.app M) hW
  have h5 := congrArg (fun i => i.hom.app M)
    (Sheaf.modulePullbackTwoIso_ringedToposIsoSymm.{u + 1}
      (Sheaf.RingedToposMorphism.associator (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))
  simp only [Iso.symm_hom] at h5
  simp only [hTransC, Iso.trans_hom, NatTrans.comp_app] at h
  rw [h5] at h
  exact h

/-- Middle identification for the pasting law: the two displayed chains differ
only in the middle two-morphism chain, which is identified by hypothesis. -/
@[blueprint "projective_bundle_zariski_base_change_comp_square_mid"]
theorem projectiveBundleZariskiBaseChange_comp_square_mid {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (z : Sheaf.RingedToposMorphism.Iso (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)) (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
    (sq_fg : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)) (etaleZariskiRingedToposMorphism T₀)) (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))))
    (c2 : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀))) (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))))
    (c5 : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))) (Sheaf.RingedToposMorphism.comp (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁))) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))
    (cZ : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (etaleZariskiRingedToposMorphism T₀)) (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g)) (etaleZariskiRingedToposMorphism T₀)))
    (cL : Sheaf.RingedToposMorphism.Iso (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g)) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))) (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂) (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀)))))
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T₂).1))
    (hChain : ((Sheaf.modulePullbackTwoIso.{u + 1} (Sheaf.RingedToposMorphism.associator (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀)))).hom.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} c2)).hom.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} (Sheaf.RingedToposMorphism.associator (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).inv.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} c5)).hom.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} (Sheaf.RingedToposMorphism.associator (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).hom.app M =
      ((Sheaf.modulePullbackTwoIso.{u + 1} cZ)).hom.app M ≫
        ((Sheaf.modulePullbackTwoIso.{u + 1} sq_fg)).hom.app M ≫
        ((Sheaf.modulePullbackTwoIso.{u + 1} cL)).hom.app M) :
    (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀)).map (((Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f))).inv.app M) ≫
      ((Sheaf.modulePullbackCompIso.{u + 1} (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (etaleZariskiRingedToposMorphism T₀))).inv.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} (Sheaf.RingedToposMorphism.associator (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f) (etaleZariskiRingedToposMorphism T₀)))).hom.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} c2)).hom.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} (Sheaf.RingedToposMorphism.associator (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (etaleZariskiRingedToposMorphism T₁) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).inv.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} c5)).hom.app M ≫
      ((Sheaf.modulePullbackTwoIso.{u + 1} (Sheaf.RingedToposMorphism.associator (etaleZariskiRingedToposMorphism T₂) (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).hom.app M ≫
      ((Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T₂) (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).hom.app M ≫
      ((Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂)) (Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).hom.app M =
    (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀)).map (((Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f))).inv.app M) ≫
    ((Sheaf.modulePullbackCompIso.{u + 1} (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g) (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) (etaleZariskiRingedToposMorphism T₀))).inv.app M ≫
    ((Sheaf.modulePullbackTwoIso.{u + 1} cZ)).hom.app M ≫
    ((Sheaf.modulePullbackTwoIso.{u + 1} sq_fg)).hom.app M ≫
    ((Sheaf.modulePullbackTwoIso.{u + 1} cL)).hom.app M ≫
    ((Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism T₂) (Sheaf.RingedToposMorphism.comp (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).hom.app M ≫
    ((Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₂)) (Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism (schemeStackMap g) (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁)) (inducedEtaleRingedToposMorphism (schemeStackMap f) (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).hom.app M := by
  slice_lhs 3 7 => rw [hChain]
  simp only [Category.assoc]

/-- Pasting law for the module pullback squares of the Zariski-etale squares: the
horizontal paste of the pullback squares for `f` and `g` is the transport of the
pullback square for the composite along the inverse composition comparisons, the
inverse two-morphism comparison of the given composite 2-cell, and the induced
etale composition identification. -/
@[blueprint "projective_bundle_zariski_base_change_comp_square"]
theorem projectiveBundleZariskiBaseChange_comp_square {T₀ T₁ T₂ : Scheme.{u}}
    (f : T₀ ⟶ T₁) (g : T₁ ⟶ T₂)
    (z : Sheaf.RingedToposMorphism.Iso
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)))
    (sq_f : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} f)
        (etaleZariskiRingedToposMorphism T₀))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₁)
        (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))
    (sq_g : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
        (etaleZariskiRingedToposMorphism T₁))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂)
        (inducedEtaleRingedToposMorphism (schemeStackMap g)
          (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₁))))
    (sq_fg : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp (zariskiLiftedRingedToposMorphism.{u, u + 1} (f ≫ g))
        (etaleZariskiRingedToposMorphism T₀))
      (Sheaf.RingedToposMorphism.comp (etaleZariskiRingedToposMorphism T₂)
        (inducedEtaleRingedToposMorphism (schemeStackMap (f ≫ g))
          (schemeStack_isDeligneMumford T₂) (schemeStack_isDeligneMumford T₀))))
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} T₂).1)) :
    ((Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _
        (zariskiLiftedRingedToposMorphism.{u, u + 1} g))
        (schemeCurveIndexPullbackSquare f sq_f)) ≪≫
      (Functor.isoWhiskerRight (schemeCurveIndexPullbackSquare g sq_g)
        (Sheaf.modulePullback.{u + 1} _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap f)
            (schemeStack_isDeligneMumford T₁) (schemeStack_isDeligneMumford T₀))))).hom.app M =
    ((Functor.isoWhiskerRight
          (Sheaf.modulePullbackCompIso.{u + 1}
            (zariskiLiftedRingedToposMorphism.{u, u + 1} g)
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).symm
          (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀))) ≪≫
      (Functor.isoWhiskerRight (Sheaf.modulePullbackTwoIso.{u + 1} z).symm
        (Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism T₀))) ≪≫
      (schemeCurveIndexPullbackSquare (f ≫ g) sq_fg) ≪≫
      (Functor.isoWhiskerLeft (Sheaf.modulePullback.{u + 1} _ _
        (etaleZariskiRingedToposMorphism T₂))
        (projectiveBundleInducedEtaleCompIso f g))).hom.app M := by
  obtain ⟨c2, c5, -, -, -, -, hPaste⟩ :=
    projectiveBundleZariskiBaseChange_comp_square_paste f g sq_f sq_g M
  obtain ⟨cZ, cL, -, -, -, -, hTrans⟩ :=
    projectiveBundleZariskiBaseChange_comp_square_transport f g z sq_fg M
  exact hPaste.trans
    ((projectiveBundleZariskiBaseChange_comp_square_mid f g z sq_fg c2 c5 cZ cL M
      (projectiveBundleZariskiBaseChange_comp_square_twochain f g z sq_fg c2 c5 cZ cL M)).trans
      hTrans)

end HodgeAtoms.Stack
