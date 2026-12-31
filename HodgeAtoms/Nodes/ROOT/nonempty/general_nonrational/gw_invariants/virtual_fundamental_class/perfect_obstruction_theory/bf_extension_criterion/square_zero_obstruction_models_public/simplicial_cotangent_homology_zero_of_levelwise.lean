module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentBaseChangeChartCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicial_cotangent_base_change_of_levelwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.degreeRestriction_module_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite Bicategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option quotPrecheck false in
local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- If at every degree there are degreewise witnesses for which the level
cotangent base-change map induces an isomorphism on degree-zero homology,
then the total cotangent base-change map does too. -/
@[blueprint "simplicial_cotangent_section_isIso_of_level"]
theorem simplicialCotangentBaseChange_section_isIso_of_level
    {U V U' V' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (d : U ⟶ V) (d' : U' ⟶ V') (p : U' ⟶ U) (q : V' ⟶ V)
    (hw : p ≫ d = d' ≫ q)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U')))]
    (δ : Sheaf.RingedToposMorphism.Iso ((Ringed d).comp (Ringed p))
      ((Ringed q).comp (Ringed d')))
    (hδ : δ.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1 ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hw) ≪≫
      (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q d') (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d').1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d' ≫ q)).1).symm)
    (n : SemiSimplexCategoryᵒᵖ)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor)))]
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :
    let hUn := algebraicSpace_isDeligneMumford (U.obj n)
    let hVn := algebraicSpace_isDeligneMumford (V.obj n)
    let hU'n := algebraicSpace_isDeligneMumford (U'.obj n)
    let hV'n := algebraicSpace_isDeligneMumford (V'.obj n)
    let dn : (ofAlgSpace (U.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (d.app n)
    let d'n : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V'.obj n)).toSchPseudofunctor := SpaceMap (d'.app n)
    let pn : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (U.obj n)).toSchPseudofunctor := SpaceMap (p.app n)
    let qn : (ofAlgSpace (V'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (q.app n)
    let f₁ : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := pn.vcomp dn
    let f₂ : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
        (ofAlgSpace (V.obj n)).toSchPseudofunctor := d'n.vcomp qn
    let en : f₁ ≅ f₂ :=
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (p.app n).hom (d.app n).hom).symm ≪≫
      eqToIso (congrArg (fun k : U'.obj n ⟶ V.obj n => SpaceMap k)
        (congrArg (fun m : U' ⟶ V => m.app n) hw)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (d'.app n).hom (q.app n).hom
    let rdn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism dn hVn hUn
    let rd'n : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (V'.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism d'n hV'n hU'n
    let rpn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism pn hUn hU'n
    let rqn : Sheaf.RingedToposMorphism
        (structureSheafCommRing (ofAlgSpace (V.obj n)).toSchPseudofunctor)
        (structureSheafCommRing (ofAlgSpace (V'.obj n)).toSchPseudofunctor) :=
      inducedEtaleRingedToposMorphism qn hVn hV'n
    let s₁ := etaleRingedToposCompositionIso dn pn hVn hUn hU'n
    let s₂ := etaleRingedToposCompositionIso qn d'n hVn hV'n hU'n
    ∀ (δn : Sheaf.RingedToposMorphism.Iso (rdn.comp rpn) (rqn.comp rd'n)),
    ∀ (θ : Sheaf.RingedToposMorphism.Iso
          (inducedEtaleRingedToposMorphism f₁ hVn hU'n)
          (inducedEtaleRingedToposMorphism f₂ hVn hU'n))
        (β : sectionPairFunctor f₁ hVn hU'n ≅
          sectionPairFunctor f₂ hVn hU'n),
      (∀ W₁ W₂ (s : (sectionPairPresheaf f₁ W₁ hVn hU'n).obj (op W₂)),
        ((β.hom.app W₁).hom.app (op W₂)) s =
          ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W₂.v en⟩) →
      θ.toGeometricIso.alpha = Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso β) →
      (∀ A : Sheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)),
        δn.toGeometricIso.alpha.hom.app A =
          s₁.toGeometricIso.alpha.inv.app A ≫
          θ.toGeometricIso.alpha.hom.app A ≫
          s₂.toGeometricIso.alpha.hom.app A) →
      IsIso ((DerivedCategory.homologyFunctor _ 0).map
        (ringedToposCotangentBaseChange.{u + 1} rdn rd'n rqn rpn δn)) →
      IsIso (((DerivedCategory.homologyFunctor _ 0).map
        (ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p) δ)).val.app
        (op ((SimplicialSpaceEtaleSite.degreeInclusion U' n).obj W))) := by
  intro hUn hVn hU'n hV'n dn d'n pn qn f₁ f₂ en rdn rd'n rpn rqn s₁ s₂ δn θ β hβ hθ hδn hlev
  obtain ⟨eR, e₁, e₂, heq⟩ := simplicialCotangentBaseChangeChartCompat d d' p q hw δ hδ n δn θ β hβ
    hθ hδn 0 W
  have hlevval : IsIso (((DerivedCategory.homologyFunctor _ 0).map
      (ringedToposCotangentBaseChange.{u + 1} rdn rd'n rqn rpn δn)).val.app (op W)) := by
    have hi : IsIso ((DerivedCategory.homologyFunctor _ 0).map
        (ringedToposCotangentBaseChange.{u + 1} rdn rd'n rqn rpn δn)).val :=
      (isIso_iff_of_reflects_iso _ (SheafOfModules.forget _)).mpr hlev
    haveI := hi
    let α := ((DerivedCategory.homologyFunctor _ 0).map
        (ringedToposCotangentBaseChange.{u + 1} rdn rd'n rqn rpn δn)).val
    refine ⟨(CategoryTheory.inv α).app (op W), ?_, ?_⟩
    · rw [← PresheafOfModules.comp_app, CategoryTheory.IsIso.hom_inv_id]
      rfl
    · rw [← PresheafOfModules.comp_app, CategoryTheory.IsIso.inv_hom_id]
      rfl
  have htot : ((DerivedCategory.homologyFunctor _ 0).map
        (ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p) δ)).val.app
        (op ((SimplicialSpaceEtaleSite.degreeInclusion U' n).obj W)) =
      e₁.hom ≫ (ModuleCat.restrictScalars eR.inv.hom).map
        (((DerivedCategory.homologyFunctor _ 0).map
          (ringedToposCotangentBaseChange.{u + 1} rdn rd'n rqn rpn δn)).val.app (op W)) ≫
        e₂.inv := by
    have h := congrArg (· ≫ e₂.inv) heq
    simp only [Category.assoc, e₂.hom_inv_id, Category.comp_id] at h
    exact h.symm
  rw [htot]
  haveI := hlevval
  haveI : IsIso e₁.hom := ⟨⟨e₁.inv, e₁.hom_inv_id, e₁.inv_hom_id⟩⟩
  haveI : IsIso e₂.inv := ⟨⟨e₂.hom, e₂.inv_hom_id, e₂.hom_inv_id⟩⟩
  haveI : IsIso ((ModuleCat.restrictScalars eR.inv.hom).map
      (((DerivedCategory.homologyFunctor _ 0).map
        (ringedToposCotangentBaseChange.{u + 1} rdn rd'n rqn rpn δn)).val.app (op W))) :=
    CategoryTheory.Functor.map_isIso _ _
  have h₁ : IsIso e₁.hom := inferInstance
  have h₂ : IsIso e₂.inv := inferInstance
  have hR : IsIso ((ModuleCat.restrictScalars eR.inv.hom).map
      (((DerivedCategory.homologyFunctor _ 0).map
        (ringedToposCotangentBaseChange.{u + 1} rdn rd'n rqn rpn δn)).val.app (op W))) :=
    inferInstance
  exact CategoryTheory.IsIso.comp_isIso' h₁ (CategoryTheory.IsIso.comp_isIso' hR h₂)


@[blueprint "simplicial_cotangent_homology_zero_of_levelwise"]
theorem simplicialCotangentBaseChange_homology_zero_isIso_of_levelwise
    {U V U' V' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (d : U ⟶ V) (d' : U' ⟶ V') (p : U' ⟶ U) (q : V' ⟶ V)
    (hw : p ≫ d = d' ≫ q)
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U)))]
    [HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf U')))]
    (δ : Sheaf.RingedToposMorphism.Iso ((Ringed d).comp (Ringed p))
      ((Ringed q).comp (Ringed d')))
    (hδ : δ.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1 ≪≫
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hw) ≪≫
      (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q d') (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.topology _)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d').1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d' ≫ q)).1).symm)
    (hlevel : ∀ (n : SemiSimplexCategoryᵒᵖ)
      [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)))]
      [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor)))],
      let hUn := algebraicSpace_isDeligneMumford (U.obj n)
      let hVn := algebraicSpace_isDeligneMumford (V.obj n)
      let hU'n := algebraicSpace_isDeligneMumford (U'.obj n)
      let hV'n := algebraicSpace_isDeligneMumford (V'.obj n)
      let dn : (ofAlgSpace (U.obj n)).toSchPseudofunctor ⟶
          (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (d.app n)
      let d'n : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
          (ofAlgSpace (V'.obj n)).toSchPseudofunctor := SpaceMap (d'.app n)
      let pn : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
          (ofAlgSpace (U.obj n)).toSchPseudofunctor := SpaceMap (p.app n)
      let qn : (ofAlgSpace (V'.obj n)).toSchPseudofunctor ⟶
          (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (q.app n)
      let hwn : p.app n ≫ d.app n = d'.app n ≫ q.app n :=
        congrArg (fun m : U' ⟶ V => m.app n) hw
      let f₁ : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
          (ofAlgSpace (V.obj n)).toSchPseudofunctor := pn.vcomp dn
      let f₂ : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
          (ofAlgSpace (V.obj n)).toSchPseudofunctor := d'n.vcomp qn
      let en : f₁ ≅ f₂ :=
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (p.app n).hom (d.app n).hom).symm ≪≫
        eqToIso (congrArg (fun k : U'.obj n ⟶ V.obj n => SpaceMap k)
          (congrArg (fun m : U' ⟶ V => m.app n) hw)) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (d'.app n).hom (q.app n).hom
      let rdn : Sheaf.RingedToposMorphism
          (structureSheafCommRing (ofAlgSpace (V.obj n)).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor) :=
        inducedEtaleRingedToposMorphism dn hVn hUn
      let rd'n : Sheaf.RingedToposMorphism
          (structureSheafCommRing (ofAlgSpace (V'.obj n)).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :=
        inducedEtaleRingedToposMorphism d'n hV'n hU'n
      let rpn : Sheaf.RingedToposMorphism
          (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :=
        inducedEtaleRingedToposMorphism pn hUn hU'n
      let rqn : Sheaf.RingedToposMorphism
          (structureSheafCommRing (ofAlgSpace (V.obj n)).toSchPseudofunctor)
          (structureSheafCommRing (ofAlgSpace (V'.obj n)).toSchPseudofunctor) :=
        inducedEtaleRingedToposMorphism qn hVn hV'n
      let s₁ := etaleRingedToposCompositionIso dn pn hVn hUn hU'n
      let s₂ := etaleRingedToposCompositionIso qn d'n hVn hV'n hU'n
      ∃ (δn : Sheaf.RingedToposMorphism.Iso (rdn.comp rpn) (rqn.comp rd'n))
        (θ : Sheaf.RingedToposMorphism.Iso
            (inducedEtaleRingedToposMorphism f₁ hVn hU'n)
            (inducedEtaleRingedToposMorphism f₂ hVn hU'n))
          (β : sectionPairFunctor f₁ hVn hU'n ≅
            sectionPairFunctor f₂ hVn hU'n),
        (∀ W₁ W₂ (s : (sectionPairPresheaf f₁ W₁ hVn hU'n).obj (op W₂)),
          ((β.hom.app W₁).hom.app (op W₂)) s =
            ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W₂.v en⟩) ∧
        θ.toGeometricIso.alpha = Functor.isoWhiskerLeft
          (sheafToPresheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)))
          (uliftYoneda.{u + 1}.lan.mapIso β) ∧
        (∀ A : Sheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)),
          δn.toGeometricIso.alpha.hom.app A =
            s₁.toGeometricIso.alpha.inv.app A ≫
            θ.toGeometricIso.alpha.hom.app A ≫
            s₂.toGeometricIso.alpha.hom.app A) ∧
        IsIso ((DerivedCategory.homologyFunctor _ 0).map
          (ringedToposCotangentBaseChange.{u + 1} rdn rd'n rqn rpn δn))) :
    IsIso ((DerivedCategory.homologyFunctor _ 0).map
      (ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p) δ)) := by
  apply SimplicialSpaceEtaleSite.isIso_of_forall_degreeInclusion_isIso_app
  intro n W
  letI := derivedSheafLocallySmall (ringCatSheaf
    (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor))
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI := derivedSheafLocallySmall (ringCatSheaf
    (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor))
  letI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf
      (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  obtain ⟨δn, θ, β, hβ, hθ, hδn, hiso⟩ := hlevel n
  exact simplicialCotangentBaseChange_section_isIso_of_level d d' p q hw δ hδ n W δn θ β hβ
    hθ hδn hiso

end HodgeAtoms.Stack
