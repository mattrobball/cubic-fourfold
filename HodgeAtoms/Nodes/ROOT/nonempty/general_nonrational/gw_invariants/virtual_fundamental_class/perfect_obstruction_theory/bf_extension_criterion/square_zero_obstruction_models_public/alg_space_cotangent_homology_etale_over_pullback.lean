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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_etale_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_homology_epi_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.alg_space_cotangent_homology_zero_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api

/-!
# Cotangent base change for a square that is étale over a cartesian square
-/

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

set_option backward.isDefEq.respectTransparency false in
/-- Let a commutative square of algebraic spaces be étale over the fibre product. Then its cotangent
base-change map is an epimorphism on homology in degrees at least `-1` and a monomorphism on homology
in degrees at least `0`: the defect of base change starts in degree `-2`. -/
@[blueprint "alg_space_cotangent_homology_etale_over_pullback"]
theorem algSpaceCotangentBaseChange_homology_epi_mono_of_etale_over_pullback
    {U₀ V₀ U'₀ V'₀ : AlgSpace.{u}}
    (d : U₀ ⟶ V₀) (d' : U'₀ ⟶ V'₀) (p : U'₀ ⟶ U₀) (q : V'₀ ⟶ V₀)
    (hw : p ≫ d = d' ≫ q)
    (hlift : IsEtaleSpaceHom (ObjectProperty.homMk
      (pullback.lift p.hom d'.hom (congrArg InducedCategory.Hom.hom hw)) :
      U'₀ ⟶ (⟨pullback d.hom q.hom, isAlgebraicSpace_pullback d.hom q.hom
        U₀.property V'₀.property V₀.property⟩ : AlgSpace.{u})))
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace U₀).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace U'₀).toSchPseudofunctor)))] :
    let hU₀ := algebraicSpace_isDeligneMumford U₀
    let hV₀ := algebraicSpace_isDeligneMumford V₀
    let hU'₀ := algebraicSpace_isDeligneMumford U'₀
    let hV'₀ := algebraicSpace_isDeligneMumford V'₀
    let dm : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap d
    let d'm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor := SpaceMap d'
    let pm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor := SpaceMap p
    let qm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor := SpaceMap q
    let f₁ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := pm.vcomp dm
    let f₂ : (ofAlgSpace U'₀).toSchPseudofunctor ⟶
        (ofAlgSpace V₀).toSchPseudofunctor := d'm.vcomp qm
    let e₀ : f₁ ≅ f₂ :=
      CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
        (congrArg (fun k : U'₀ ⟶ V₀ => k.hom) hw)
    let rd := inducedEtaleRingedToposMorphism dm hV₀ hU₀
    let rd' := inducedEtaleRingedToposMorphism d'm hV'₀ hU'₀
    let rp := inducedEtaleRingedToposMorphism pm hU₀ hU'₀
    let rq := inducedEtaleRingedToposMorphism qm hV₀ hV'₀
    let s₁ := etaleRingedToposCompositionIso dm pm hV₀ hU₀ hU'₀
    let s₂ := etaleRingedToposCompositionIso qm d'm hV₀ hV'₀ hU'₀
    let θ := etaleRingedToposTwoCellIso hV₀ hU'₀ e₀
    ∀ (δ₀ : Sheaf.RingedToposMorphism.Iso (rd.comp rp) (rq.comp rd')),
      (∀ A : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
        δ₀.toGeometricIso.alpha.hom.app A =
          s₁.toGeometricIso.alpha.inv.app A ≫
          θ.toGeometricIso.alpha.hom.app A ≫
          s₂.toGeometricIso.alpha.hom.app A) →
      (∀ i : ℤ, -2 < i → Epi ((DerivedCategory.homologyFunctor _ i).map
        (ringedToposCotangentBaseChange.{u + 1} rd rd' rq rp δ₀))) ∧
      (∀ i : ℤ, -2 + 1 < i → Mono ((DerivedCategory.homologyFunctor _ i).map
        (ringedToposCotangentBaseChange.{u + 1} rd rd' rq rp δ₀))) := by
  intro hU₀ hV₀ hU'₀ hV'₀ dm d'm pm qm f₁ f₂ e₀ rd rd' rp rq s₁ s₂ θ δ₀ hδ₀
  let Z₀ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
    ⟨pullback d.hom q.hom,
      isAlgebraicSpace_pullback d.hom q.hom
        U₀.property V'₀.property V₀.property⟩
  let pr1 : Z₀ ⟶ U₀ := ObjectProperty.homMk (pullback.fst d.hom q.hom)
  let gZ : Z₀ ⟶ V'₀ := ObjectProperty.homMk (pullback.snd d.hom q.hom)
  let liftHom : U'₀ ⟶ Z₀ := ObjectProperty.homMk
    (pullback.lift p.hom d'.hom (congrArg InducedCategory.Hom.hom hw))
  have hw1 : pr1 ≫ d = gZ ≫ q :=
    InducedCategory.hom_ext pullback.condition
  have hw2raw : liftHom ≫ gZ = d' :=
    InducedCategory.hom_ext (pullback.lift_snd _ _ _)
  have hw2 : liftHom ≫ gZ = d' ≫ 𝟙 V'₀ :=
    hw2raw.trans (Category.comp_id _).symm
  have hp_eq : p = liftHom ≫ pr1 :=
    (InducedCategory.hom_ext (pullback.lift_fst _ _ _)).symm
  have hcartZ : IsPullback pr1.hom gZ.hom d.hom q.hom :=
    IsPullback.of_hasPullback d.hom q.hom
  let _ : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor))) := by
    let RZ := TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)
    let MZ := SheafOfModules.{u + 1} RZ
    let _ := derivedSheafLocallySmall RZ
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso MZ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard MZ))
  let hZ₀ := algebraicSpace_isDeligneMumford Z₀
  let gZm : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom gZ.hom
  let pr1m : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom pr1.hom
  let liftm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace Z₀).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom liftHom.hom
  let idm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom ((fun k : V'₀ ⟶ V'₀ => k.hom) (𝟙 V'₀))
  let e₁c := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
    (congrArg (fun k : Z₀ ⟶ V₀ => k.hom) hw1)
  let s₁c := etaleRingedToposCompositionIso dm pr1m hV₀ hU₀ hZ₀
  let s₂c := etaleRingedToposCompositionIso qm gZm hV₀ hV'₀ hZ₀
  let θc := etaleRingedToposTwoCellIso hV₀ hZ₀ e₁c
  let δ₁ := (ringedToposIsoSymm s₁c).trans (θc.trans s₂c)
  have hδ₁ : ∀ B : Sheaf (etaleTopology (ofAlgSpace V₀).toSchPseudofunctor) (Type (u + 1)),
      δ₁.toGeometricIso.alpha.hom.app B =
        s₁c.toGeometricIso.alpha.inv.app B ≫
        θc.toGeometricIso.alpha.hom.app B ≫
        s₂c.toGeometricIso.alpha.hom.app B := by
    intro B
    simp [δ₁, Sheaf.RingedToposMorphism.Iso.trans_alpha,
      (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1]
  let e₂e := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
    (congrArg (fun k : U'₀ ⟶ V'₀ => k.hom) hw2)
  let s₁e := etaleRingedToposCompositionIso gZm liftm hV'₀ hZ₀ hU'₀
  let s₂e := etaleRingedToposCompositionIso idm d'm hV'₀ hV'₀ hU'₀
  let θe := etaleRingedToposTwoCellIso hV'₀ hU'₀ e₂e
  let δ₂ := (ringedToposIsoSymm s₁e).trans (θe.trans s₂e)
  have hδ₂ : ∀ B : Sheaf (etaleTopology (ofAlgSpace V'₀).toSchPseudofunctor) (Type (u + 1)),
      δ₂.toGeometricIso.alpha.hom.app B =
        s₁e.toGeometricIso.alpha.inv.app B ≫
        θe.toGeometricIso.alpha.hom.app B ≫
        s₂e.toGeometricIso.alpha.hom.app B := by
    intro B
    simp [δ₂, Sheaf.RingedToposMorphism.Iso.trans_alpha,
      (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections _).1]
  have iso2 := algSpaceCotangentBaseChange_isIso_of_etale_lift
    gZ d' liftHom (𝟙 V'₀) hw2 rfl hlift δ₂ hδ₂
  have h0 := algSpaceCotangentBaseChange_homology_zero_isIso_of_cartesian d gZ pr1 q hw1 hcartZ
    δ₁ hδ₁
  let rpr1 := inducedEtaleRingedToposMorphism pr1m hU₀ hZ₀
  have hle := (Sheaf.ringedToposTotalLeftPullback_structures _ _ rpr1).2.1 0 _
    (ringedToposCotangentComplex_isLE.{u + 1} rd)
  exact algSpaceCotangentBaseChange_homology_epi_mono_of_paste
    d gZ d' pr1 q liftHom (𝟙 V'₀) p
    hw1 hw2 hp_eq q (Category.id_comp q).symm hw δ₁ hδ₁ δ₂ hδ₂ (-2)
    (fun i hi => algSpaceCotangentBaseChange_homology_epi_of_cartesian d gZ pr1 q hw1 hcartZ
      i (by lia) δ₁ hδ₁)
    (fun i hi => by
      rcases (show 0 = i ∨ 0 < i by lia) with rfl | h
      · exact @IsIso.mono_of_iso _ _ _ _ _ h0
      · exact ((DerivedCategory.isLE_iff _ 0).mp hle i h).mono _)
    iso2 δ₀ hδ₀

end HodgeAtoms.Stack
