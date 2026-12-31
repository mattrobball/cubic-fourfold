module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_whisker_comp_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_eq_comp_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Left-congruence for `≪≫` (kernel-small). -/
private theorem paste_iso_trans_left_eq {C : Type (u + 2)} [Category.{u + 2} C]
    {X Y Z : C} {a b : X ≅ Y} (c : Y ≅ Z) (h : a = b) :
    a ≪≫ c = b ≪≫ c := by rw [h]

/-- Right-congruence for `≪≫` (kernel-small). -/
private theorem paste_iso_trans_right_eq {C : Type (u + 2)} [Category.{u + 2} C]
    {X Y Z : C} (a : X ≅ Y) {b c : Y ≅ Z} (h : b = c) :
    a ≪≫ b = a ≪≫ c := by rw [h]

/-- Congruence for `isoWhiskerLeft` (kernel-small). -/
private theorem paste_iso_whiskerLeft_eq
    {C D E : Type (u + 2)}
    [Category.{u + 1, u + 2} C] [Category.{u + 1, u + 2} D] [Category.{u + 1, u + 2} E]
    (F : C ⥤ D) {G H : D ⥤ E} {a b : G ≅ H} (h : a = b) :
    Functor.isoWhiskerLeft F a = Functor.isoWhiskerLeft F b := by rw [h]

/-- Congruence for `isoWhiskerRight` (kernel-small). -/
private theorem paste_iso_whiskerRight_eq
    {C D E : Type (u + 2)}
    [Category.{u + 1, u + 2} C] [Category.{u + 1, u + 2} D] [Category.{u + 1, u + 2} E]
    {F G : C ⥤ D} {a b : F ≅ G} (H : D ⥤ E) (h : a = b) :
    Functor.isoWhiskerRight a H = Functor.isoWhiskerRight b H := by rw [h]

/-- Congruence for `Iso.symm` (kernel-small). -/
private theorem paste_iso_symm_eq {C : Type (u + 2)} [Category.{u + 2} C]
    {X Y : C} {a b : X ≅ Y} (h : a = b) : a.symm = b.symm := by rw [h]

set_option backward.isDefEq.respectTransparency false in
/-- Finish of step1 after α-subst and head whiskerLeft expansion: expand remaining
whiskers, reassociate, apply S1 and cancel. -/
private theorem algSpaceCotangentBaseChange_paste_step1_finish
    {U₀ V₀ Z₀ V'₀ U'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (gZ : Z₀ ⟶ V'₀) (d' : U'₀ ⟶ V'₀)
    (pr1 : Z₀ ⟶ U₀) (q : V'₀ ⟶ V₀) (lift : U'₀ ⟶ Z₀) (w : V'₀ ⟶ V'₀) (p : U'₀ ⟶ U₀)
    (hw1 : pr1 ≫ d = gZ ≫ q)
    (hw2 : lift ≫ gZ = d' ≫ w)
    (hp : p = lift ≫ pr1)
    (qOuter : V'₀ ⟶ V₀) (hqOuter : qOuter = w ≫ q)
    (hw : p ≫ d = d' ≫ qOuter)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace U₀).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace U'₀).toSchPseudofunctor)))] :
    let hU₀ := algebraicSpace_isDeligneMumford U₀
    let hV₀ := algebraicSpace_isDeligneMumford V₀
    let hZ₀ := algebraicSpace_isDeligneMumford Z₀
    let hV'₀ := algebraicSpace_isDeligneMumford V'₀
    let hU'₀ := algebraicSpace_isDeligneMumford U'₀
    let dm : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap d
    let gZm : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor := SpaceMap gZ
    let d'm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor := SpaceMap d'
    let pr1m : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor := SpaceMap pr1
    let qm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap q
    let liftm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace Z₀).toSchPseudofunctor := SpaceMap lift
    let pm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor := SpaceMap p
    let idm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
      SpaceMap w
    let rd := inducedEtaleRingedToposMorphism dm hV₀ hU₀
    let rgZ := inducedEtaleRingedToposMorphism gZm hV'₀ hZ₀
    let rd' := inducedEtaleRingedToposMorphism d'm hV'₀ hU'₀
    let rpr1 := inducedEtaleRingedToposMorphism pr1m hU₀ hZ₀
    let rq := inducedEtaleRingedToposMorphism qm hV₀ hV'₀
    let rlift := inducedEtaleRingedToposMorphism liftm hZ₀ hU'₀
    let rp := inducedEtaleRingedToposMorphism pm hU₀ hU'₀
    let rid := inducedEtaleRingedToposMorphism idm hV'₀ hV'₀
    let f₁c : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := pr1m.vcomp dm
    let f₂c : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := gZm.vcomp qm
    let e₁c : f₁c ≅ f₂c :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw1)
    let s₁c := etaleRingedToposCompositionIso dm pr1m hV₀ hU₀ hZ₀
    let s₂c := etaleRingedToposCompositionIso qm gZm hV₀ hV'₀ hZ₀
    let θc := etaleRingedToposTwoCellIso hV₀ hZ₀ e₁c
    let f₁e : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V'₀).toSchPseudofunctor := liftm.vcomp gZm
    let f₂e : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V'₀).toSchPseudofunctor := d'm.vcomp idm
    let e₂e : f₁e ≅ f₂e :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : U'₀ ⟶ V'₀ => k.hom) hw2)
    let s₁e := etaleRingedToposCompositionIso gZm liftm hV'₀ hZ₀ hU'₀
    let s₂e := etaleRingedToposCompositionIso idm d'm hV'₀ hV'₀ hU'₀
    let θe := etaleRingedToposTwoCellIso hV'₀ hU'₀ e₂e
    let outer : (ofAlgSpace V'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap qOuter
    let rOuter := inducedEtaleRingedToposMorphism outer hV₀ hV'₀
    let f₁ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := pm.vcomp dm
    let f₂ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := d'm.vcomp outer
    let e₀ : f₁ ≅ f₂ :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : U'₀ ⟶ V₀ => k.hom) hw)
    let s₁ := etaleRingedToposCompositionIso dm pm hV₀ hU₀ hU'₀
    let s₂ := etaleRingedToposCompositionIso outer d'm hV₀ hV'₀ hU'₀
    let θ := etaleRingedToposTwoCellIso hV₀ hU'₀ e₀
    ∀ (hpm : pm = liftm.vcomp pr1m) (houter : outer = idm.vcomp qm),
    ∀ (hS1 : Functor.isoWhiskerLeft rd.geometric.L
          (eqToIso (congrArg (fun φ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
            (ofAlgSpace U₀).toSchPseudofunctor =>
            (inducedEtaleRingedToposMorphism φ hU₀ hU'₀).geometric.L) hpm)) ≪≫
          Functor.isoWhiskerLeft rd.geometric.L
            (etaleRingedToposCompositionIso pr1m liftm hU₀ hZ₀
              hU'₀).toGeometricIso.alpha =
        ((((s₁.toGeometricIso.alpha.symm ≪≫
            (etaleRingedToposTwoCellIso hV₀ hU'₀
              (eqToIso (congrArg (fun φ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
                (ofAlgSpace U₀).toSchPseudofunctor =>
                φ.vcomp dm) hpm))).toGeometricIso.alpha) ≪≫
          (etaleRingedToposTwoCellIso hV₀ hU'₀
            (Pseudofunctor.StrongTrans.associator liftm pr1m
              dm)).toGeometricIso.alpha) ≪≫
          (etaleRingedToposCompositionIso (pr1m.vcomp dm) liftm hV₀ hZ₀
            hU'₀).toGeometricIso.alpha) ≪≫
          Functor.isoWhiskerRight s₁c.toGeometricIso.alpha rlift.geometric.L) ≪≫
          Functor.associator rd.geometric.L rpr1.geometric.L rlift.geometric.L),
    ∀ (hcancel_mid : ∀ {C : Type (u + 2)} [Category.{u + 2} C] {X Y Z : C} (x : X ≅ Y)
        (a : Y ≅ Z), ((x ≪≫ a) ≪≫ a.symm) = x),
    ∀ (hcancelW : ∀ {C D E : Type (u + 2)} [Category.{u + 1, u + 2} C] [Category.{u + 1, u + 2} D]
        [Category.{u + 1, u + 2} E] {F G : C ⥤ D} (a : F ≅ G) (H : D ⥤ E) {X : C ⥤ E}
        (x : X ≅ F ⋙ H),
        ((x ≪≫ Functor.isoWhiskerRight a H) ≪≫ Functor.isoWhiskerRight a.symm H) = x),
    (Functor.isoWhiskerLeft rd.geometric.L
          (eqToIso (congrArg (fun φ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
            (ofAlgSpace U₀).toSchPseudofunctor =>
            (inducedEtaleRingedToposMorphism φ hU₀ hU'₀).geometric.L) hpm)) ≪≫
        Functor.isoWhiskerLeft rd.geometric.L
          (etaleRingedToposCompositionIso pr1m liftm hU₀ hZ₀
            hU'₀).toGeometricIso.alpha) ≪≫ (
          (Functor.associator rd.geometric.L rpr1.geometric.L rlift.geometric.L).symm ≪≫ (
          Functor.isoWhiskerRight
              (s₁c.toGeometricIso.alpha.symm ≪≫ θc.toGeometricIso.alpha ≪≫
                s₂c.toGeometricIso.alpha) rlift.geometric.L ≪≫ (
          Functor.associator rq.geometric.L rgZ.geometric.L rlift.geometric.L ≪≫ (
          Functor.isoWhiskerLeft rq.geometric.L
              (s₁e.toGeometricIso.alpha.symm ≪≫ θe.toGeometricIso.alpha ≪≫
                s₂e.toGeometricIso.alpha) ≪≫ (
          (Functor.associator rq.geometric.L rid.geometric.L rd'.geometric.L).symm ≪≫ (
          Functor.isoWhiskerRight
            (eqToIso (congrArg (fun φ : (ofAlgSpace V'₀).toSchPseudofunctor ⟶
              (ofAlgSpace V₀).toSchPseudofunctor =>
              (inducedEtaleRingedToposMorphism φ hV₀ hV'₀).geometric.L) houter) ≪≫
              (etaleRingedToposCompositionIso qm idm hV₀ hV'₀
                hV'₀).toGeometricIso.alpha).symm rd'.geometric.L)))))) =
        s₁.toGeometricIso.alpha.symm ≪≫ (
          (etaleRingedToposTwoCellIso hV₀ hU'₀
            (eqToIso (congrArg (fun φ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
              (ofAlgSpace U₀).toSchPseudofunctor =>
              φ.vcomp dm) hpm))).toGeometricIso.alpha ≪≫ (
          (etaleRingedToposTwoCellIso hV₀ hU'₀
            (Pseudofunctor.StrongTrans.associator liftm pr1m
              dm)).toGeometricIso.alpha ≪≫ (
          (etaleRingedToposCompositionIso (pr1m.vcomp dm) liftm hV₀ hZ₀
            hU'₀).toGeometricIso.alpha ≪≫ (
          Functor.isoWhiskerRight θc.toGeometricIso.alpha rlift.geometric.L ≪≫ (
          Functor.isoWhiskerRight s₂c.toGeometricIso.alpha rlift.geometric.L ≪≫ (
          Functor.associator rq.geometric.L rgZ.geometric.L rlift.geometric.L ≪≫ (
          Functor.isoWhiskerLeft rq.geometric.L s₁e.toGeometricIso.alpha.symm ≪≫ (
          Functor.isoWhiskerLeft rq.geometric.L θe.toGeometricIso.alpha ≪≫ (
          Functor.isoWhiskerLeft rq.geometric.L s₂e.toGeometricIso.alpha ≪≫ (
          (Functor.associator rq.geometric.L rid.geometric.L rd'.geometric.L).symm ≪≫ (
          Functor.isoWhiskerRight
            (etaleRingedToposCompositionIso qm idm hV₀ hV'₀
              hV'₀).toGeometricIso.alpha.symm rd'.geometric.L ≪≫ (
          Functor.isoWhiskerRight
            (eqToIso (congrArg (fun φ : (ofAlgSpace V'₀).toSchPseudofunctor ⟶
              (ofAlgSpace V₀).toSchPseudofunctor =>
              (inducedEtaleRingedToposMorphism φ hV₀ hV'₀).geometric.L) houter)).symm
    rd'.geometric.L)))))))))))) := by
  intro hU₀ hV₀ hZ₀ hV'₀ hU'₀ dm gZm d'm pr1m qm liftm pm idm rd rgZ rd' rpr1 rq rlift
    rp rid f₁c f₂c e₁c s₁c s₂c θc f₁e f₂e e₂e s₁e s₂e θe outer rOuter f₁ f₂ e₀ s₁ s₂ θ
    hpm houter hS1 hcancel_mid hcancelW
  have hsymm_trans : ∀ {C : Type (u + 2)} [Category.{u + 2} C] {X Y Z : C}
      (a : X ≅ Y) (b : Y ≅ Z), (a ≪≫ b).symm = b.symm ≪≫ a.symm := by
    intro C _ X Y Z a b
    apply Iso.ext
    simp [Iso.trans_hom, Iso.symm_hom]
  simp only [hsymm_trans, Functor.isoWhiskerLeft_trans,
    Functor.isoWhiskerRight_trans, ← Iso.trans_assoc]
  rw [hS1, hcancel_mid, hcancelW]

set_option backward.isDefEq.respectTransparency false in
/-- Step 1 of the pasted cotangent α-equality (expand δ/σ then cancel via S1). -/
theorem algSpaceCotangentBaseChange_paste_step1
    {U₀ V₀ Z₀ V'₀ U'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (gZ : Z₀ ⟶ V'₀) (d' : U'₀ ⟶ V'₀)
    (pr1 : Z₀ ⟶ U₀) (q : V'₀ ⟶ V₀) (lift : U'₀ ⟶ Z₀) (w : V'₀ ⟶ V'₀) (p : U'₀ ⟶ U₀)
    (hw1 : pr1 ≫ d = gZ ≫ q)
    (hw2 : lift ≫ gZ = d' ≫ w)
    (hp : p = lift ≫ pr1)
    (qOuter : V'₀ ⟶ V₀) (hqOuter : qOuter = w ≫ q)
    (hw : p ≫ d = d' ≫ qOuter)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace U₀).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace U'₀).toSchPseudofunctor)))] :
    let hU₀ := algebraicSpace_isDeligneMumford U₀
    let hV₀ := algebraicSpace_isDeligneMumford V₀
    let hZ₀ := algebraicSpace_isDeligneMumford Z₀
    let hV'₀ := algebraicSpace_isDeligneMumford V'₀
    let hU'₀ := algebraicSpace_isDeligneMumford U'₀
    let dm : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap d
    let gZm : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor := SpaceMap gZ
    let d'm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor := SpaceMap d'
    let pr1m : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor := SpaceMap pr1
    let qm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap q
    let liftm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace Z₀).toSchPseudofunctor := SpaceMap lift
    let pm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor := SpaceMap p
    let idm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
      SpaceMap w
    let rd := inducedEtaleRingedToposMorphism dm hV₀ hU₀
    let rgZ := inducedEtaleRingedToposMorphism gZm hV'₀ hZ₀
    let rd' := inducedEtaleRingedToposMorphism d'm hV'₀ hU'₀
    let rpr1 := inducedEtaleRingedToposMorphism pr1m hU₀ hZ₀
    let rq := inducedEtaleRingedToposMorphism qm hV₀ hV'₀
    let rlift := inducedEtaleRingedToposMorphism liftm hZ₀ hU'₀
    let rp := inducedEtaleRingedToposMorphism pm hU₀ hU'₀
    let rid := inducedEtaleRingedToposMorphism idm hV'₀ hV'₀
    let f₁c : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := pr1m.vcomp dm
    let f₂c : (ofAlgSpace Z₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := gZm.vcomp qm
    let e₁c : f₁c ≅ f₂c :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw1)
    let s₁c := etaleRingedToposCompositionIso dm pr1m hV₀ hU₀ hZ₀
    let s₂c := etaleRingedToposCompositionIso qm gZm hV₀ hV'₀ hZ₀
    let θc := etaleRingedToposTwoCellIso hV₀ hZ₀ e₁c
    let f₁e : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V'₀).toSchPseudofunctor := liftm.vcomp gZm
    let f₂e : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V'₀).toSchPseudofunctor := d'm.vcomp idm
    let e₂e : f₁e ≅ f₂e :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : U'₀ ⟶ V'₀ => k.hom) hw2)
    let s₁e := etaleRingedToposCompositionIso gZm liftm hV'₀ hZ₀ hU'₀
    let s₂e := etaleRingedToposCompositionIso idm d'm hV'₀ hV'₀ hU'₀
    let θe := etaleRingedToposTwoCellIso hV'₀ hU'₀ e₂e
    let outer : (ofAlgSpace V'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap qOuter
    let rOuter := inducedEtaleRingedToposMorphism outer hV₀ hV'₀
    let f₁ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := pm.vcomp dm
    let f₂ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := d'm.vcomp outer
    let e₀ : f₁ ≅ f₂ :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : U'₀ ⟶ V₀ => k.hom) hw)
    let s₁ := etaleRingedToposCompositionIso dm pm hV₀ hU₀ hU'₀
    let s₂ := etaleRingedToposCompositionIso outer d'm hV₀ hV'₀ hU'₀
    let θ := etaleRingedToposTwoCellIso hV₀ hU'₀ e₀
    ∀ (δ₁ : Sheaf.RingedToposMorphism.Iso (rd.comp rpr1) (rq.comp rgZ)),
      (∀ A : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
        δ₁.toGeometricIso.alpha.hom.app A =
          s₁c.toGeometricIso.alpha.inv.app A ≫
          θc.toGeometricIso.alpha.hom.app A ≫
          s₂c.toGeometricIso.alpha.hom.app A) →
    ∀ (δ₂ : Sheaf.RingedToposMorphism.Iso (rgZ.comp rlift) (rid.comp rd')),
      (∀ A : Sheaf (etaleTopology (ofAlgSpace V'₀).toSchPseudofunctor) (Type (u + 1)),
        δ₂.toGeometricIso.alpha.hom.app A =
          s₁e.toGeometricIso.alpha.inv.app A ≫
          θe.toGeometricIso.alpha.hom.app A ≫
          s₂e.toGeometricIso.alpha.hom.app A) →
    ∀ (δ₀ : Sheaf.RingedToposMorphism.Iso (rd.comp rp) (rOuter.comp rd')),
      (∀ A : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
        δ₀.toGeometricIso.alpha.hom.app A =
          s₁.toGeometricIso.alpha.inv.app A ≫
          θ.toGeometricIso.alpha.hom.app A ≫
          s₂.toGeometricIso.alpha.hom.app A) →
    ∀ (hpm : pm = liftm.vcomp pr1m) (houter : outer = idm.vcomp qm)
      (σP : Sheaf.RingedToposMorphism.Iso rp (rpr1.comp rlift))
      (σQ : Sheaf.RingedToposMorphism.Iso rOuter (rq.comp rid))
      (hσP : σP =
        (etaleRingedToposTwoCellIso hU₀ hU'₀ (eqToIso hpm)).trans
          (etaleRingedToposCompositionIso pr1m liftm hU₀ hZ₀ hU'₀))
      (hσQ : σQ =
        (etaleRingedToposTwoCellIso hV₀ hV'₀ (eqToIso houter)).trans
          (etaleRingedToposCompositionIso qm idm hV₀ hV'₀ hV'₀)),
    ∀ (hδ₁α : δ₁.toGeometricIso.alpha =
        s₁c.toGeometricIso.alpha.symm ≪≫ θc.toGeometricIso.alpha ≪≫
          s₂c.toGeometricIso.alpha),
    ∀ (hδ₂α : δ₂.toGeometricIso.alpha =
        s₁e.toGeometricIso.alpha.symm ≪≫ θe.toGeometricIso.alpha ≪≫
          s₂e.toGeometricIso.alpha),
    ∀ (hσPα : σP.toGeometricIso.alpha =
        eqToIso (congrArg (fun φ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
          (ofAlgSpace U₀).toSchPseudofunctor =>
          (inducedEtaleRingedToposMorphism φ hU₀ hU'₀).geometric.L) hpm) ≪≫
          (etaleRingedToposCompositionIso pr1m liftm hU₀ hZ₀ hU'₀).toGeometricIso.alpha),
    ∀ (hσQα : σQ.toGeometricIso.alpha =
        eqToIso (congrArg (fun φ : (ofAlgSpace V'₀).toSchPseudofunctor ⟶
          (ofAlgSpace V₀).toSchPseudofunctor =>
          (inducedEtaleRingedToposMorphism φ hV₀ hV'₀).geometric.L) houter) ≪≫
          (etaleRingedToposCompositionIso qm idm hV₀ hV'₀ hV'₀).toGeometricIso.alpha),
    ∀ (hS1 : Functor.isoWhiskerLeft rd.geometric.L
          (eqToIso (congrArg (fun φ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
            (ofAlgSpace U₀).toSchPseudofunctor =>
            (inducedEtaleRingedToposMorphism φ hU₀ hU'₀).geometric.L) hpm)) ≪≫
          Functor.isoWhiskerLeft rd.geometric.L
            (etaleRingedToposCompositionIso pr1m liftm hU₀ hZ₀
              hU'₀).toGeometricIso.alpha =
        ((((s₁.toGeometricIso.alpha.symm ≪≫
            (etaleRingedToposTwoCellIso hV₀ hU'₀
              (eqToIso (congrArg (fun φ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
                (ofAlgSpace U₀).toSchPseudofunctor =>
                φ.vcomp dm) hpm))).toGeometricIso.alpha) ≪≫
          (etaleRingedToposTwoCellIso hV₀ hU'₀
            (Pseudofunctor.StrongTrans.associator liftm pr1m
              dm)).toGeometricIso.alpha) ≪≫
          (etaleRingedToposCompositionIso (pr1m.vcomp dm) liftm hV₀ hZ₀
            hU'₀).toGeometricIso.alpha) ≪≫
          Functor.isoWhiskerRight s₁c.toGeometricIso.alpha rlift.geometric.L) ≪≫
          Functor.associator rd.geometric.L rpr1.geometric.L rlift.geometric.L),
    ∀ (hcancel_mid : ∀ {C : Type (u + 2)} [Category.{u + 2} C] {X Y Z : C} (x : X ≅ Y)
        (a : Y ≅ Z), ((x ≪≫ a) ≪≫ a.symm) = x),
    ∀ (hcancelW : ∀ {C D E : Type (u + 2)} [Category.{u + 1, u + 2} C] [Category.{u + 1, u + 2} D]
        [Category.{u + 1, u + 2} E] {F G : C ⥤ D} (a : F ≅ G) (H : D ⥤ E) {X : C ⥤ E}
        (x : X ≅ F ⋙ H),
        ((x ≪≫ Functor.isoWhiskerRight a H) ≪≫ Functor.isoWhiskerRight a.symm H) = x),
    Functor.isoWhiskerLeft rd.geometric.L σP.toGeometricIso.alpha ≪≫ (
          (Functor.associator rd.geometric.L rpr1.geometric.L rlift.geometric.L).symm ≪≫ (
          Functor.isoWhiskerRight δ₁.toGeometricIso.alpha rlift.geometric.L ≪≫ (
          Functor.associator rq.geometric.L rgZ.geometric.L rlift.geometric.L ≪≫ (
          Functor.isoWhiskerLeft rq.geometric.L δ₂.toGeometricIso.alpha ≪≫ (
          (Functor.associator rq.geometric.L rid.geometric.L rd'.geometric.L).symm ≪≫ (
          Functor.isoWhiskerRight σQ.toGeometricIso.alpha.symm rd'.geometric.L)))))) =
        s₁.toGeometricIso.alpha.symm ≪≫ (
          (etaleRingedToposTwoCellIso hV₀ hU'₀
            (eqToIso (congrArg (fun φ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
              (ofAlgSpace U₀).toSchPseudofunctor =>
              φ.vcomp dm) hpm))).toGeometricIso.alpha ≪≫ (
          (etaleRingedToposTwoCellIso hV₀ hU'₀
            (Pseudofunctor.StrongTrans.associator liftm pr1m
              dm)).toGeometricIso.alpha ≪≫ (
          (etaleRingedToposCompositionIso (pr1m.vcomp dm) liftm hV₀ hZ₀
            hU'₀).toGeometricIso.alpha ≪≫ (
          Functor.isoWhiskerRight θc.toGeometricIso.alpha rlift.geometric.L ≪≫ (
          Functor.isoWhiskerRight s₂c.toGeometricIso.alpha rlift.geometric.L ≪≫ (
          Functor.associator rq.geometric.L rgZ.geometric.L rlift.geometric.L ≪≫ (
          Functor.isoWhiskerLeft rq.geometric.L s₁e.toGeometricIso.alpha.symm ≪≫ (
          Functor.isoWhiskerLeft rq.geometric.L θe.toGeometricIso.alpha ≪≫ (
          Functor.isoWhiskerLeft rq.geometric.L s₂e.toGeometricIso.alpha ≪≫ (
          (Functor.associator rq.geometric.L rid.geometric.L rd'.geometric.L).symm ≪≫ (
          Functor.isoWhiskerRight
            (etaleRingedToposCompositionIso qm idm hV₀ hV'₀
              hV'₀).toGeometricIso.alpha.symm rd'.geometric.L ≪≫ (
          Functor.isoWhiskerRight
            (eqToIso (congrArg (fun φ : (ofAlgSpace V'₀).toSchPseudofunctor ⟶
              (ofAlgSpace V₀).toSchPseudofunctor =>
              (inducedEtaleRingedToposMorphism φ hV₀ hV'₀).geometric.L) houter)).symm
    rd'.geometric.L)))))))))))) := by
  intro hU₀ hV₀ hZ₀ hV'₀ hU'₀ dm gZm d'm pr1m qm liftm pm idm rd rgZ rd' rpr1 rq rlift
    rp rid f₁c f₂c e₁c s₁c s₂c θc f₁e f₂e e₂e s₁e s₂e θe outer rOuter f₁ f₂ e₀ s₁ s₂ θ
    δ₁ hδ₁ δ₂ hδ₂ δ₀ hδ₀ hpm houter σP σQ hσP hσQ
    hδ₁α hδ₂α hσPα hσQα hS1 hcancel_mid hcancelW
  have hsymm_trans : ∀ {C : Type (u + 2)} [Category.{u + 2} C] {X Y Z : C}
      (a : X ≅ Y) (b : Y ≅ Z), (a ≪≫ b).symm = b.symm ≪≫ a.symm := by
    intro C _ X Y Z a b
    apply Iso.ext
    simp [Iso.trans_hom, Iso.symm_hom]
  -- Replace α-factors via kernel-small congruence lemmas (A ≪≫ (B ≪≫ (C ≪≫ ...))).
  refine (paste_iso_trans_left_eq _
      (paste_iso_whiskerLeft_eq rd.geometric.L hσPα)).trans ?_
  refine (paste_iso_trans_right_eq _
      (paste_iso_trans_right_eq _
        (paste_iso_trans_left_eq _
          (paste_iso_whiskerRight_eq rlift.geometric.L hδ₁α)))).trans ?_
  refine (paste_iso_trans_right_eq _
      (paste_iso_trans_right_eq _
        (paste_iso_trans_right_eq _
          (paste_iso_trans_right_eq _
            (paste_iso_trans_left_eq _
              (paste_iso_whiskerLeft_eq rq.geometric.L hδ₂α)))))).trans ?_
  refine (paste_iso_trans_right_eq _
      (paste_iso_trans_right_eq _
        (paste_iso_trans_right_eq _
          (paste_iso_trans_right_eq _
            (paste_iso_trans_right_eq _
              (paste_iso_trans_right_eq _
                (paste_iso_whiskerRight_eq rd'.geometric.L
                  (paste_iso_symm_eq hσQα)))))))).trans ?_
  refine (paste_iso_trans_left_eq _
      (Functor.isoWhiskerLeft_trans rd.geometric.L _ _)).trans ?_
  exact
    algSpaceCotangentBaseChange_paste_step1_finish d gZ d' pr1 q lift w p hw1 hw2 hp
      qOuter hqOuter hw hpm houter hS1 hcancel_mid hcancelW

end HodgeAtoms.Stack
