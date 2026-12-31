module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentBaseChangeChartCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.degreeRestriction_module_isIso
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- The degreewise two-cell witnesses for a strictly commuting square: at each
degree, the 2-cell `eₙ` between the two composite stack maps induces, by the
two-cell clause of `etaleRingedToposCoherence`, an invertible ringed-topos
2-morphism `θ` whose inverse-image comparison is the left-Kan extension of the
section-pair isomorphism `β` acting by whiskering with `eₙ` on each chart. -/
theorem simplicialSpaceEtaleDegreeSquareCoherence
    {U V U' V' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (d : U ⟶ V) (d' : U' ⟶ V') (p : U' ⟶ U) (q : V' ⟶ V)
    (hw : p ≫ d = d' ≫ q) (n : SemiSimplexCategoryᵒᵖ) :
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
      eqToIso (congrArg (fun k : U'.obj n ⟶ V.obj n => SpaceMap k) hwn) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp
        (d'.app n).hom (q.app n).hom
    ∃ (θ : Sheaf.RingedToposMorphism.Iso
          (inducedEtaleRingedToposMorphism f₁ hVn hU'n)
          (inducedEtaleRingedToposMorphism f₂ hVn hU'n))
        (β : sectionPairFunctor f₁ hVn hU'n ≅
          sectionPairFunctor f₂ hVn hU'n),
      (∀ W₁ W₂ (s : (sectionPairPresheaf f₁ W₁ hVn hU'n).obj (op W₂)),
        ((β.hom.app W₁).hom.app (op W₂)) s =
          ⟨s.1, s.2 ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W₂.v en⟩) ∧
      θ.toGeometricIso.alpha = Functor.isoWhiskerLeft
        (sheafToPresheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)))
        (uliftYoneda.{u + 1}.lan.mapIso β) := by
  intro hUn hVn hU'n hV'n dn d'n pn qn hwn f₁ f₂ en
  exact etaleRingedToposCoherence.2.2 hVn hU'n en

/-- Pasting a degreewise two-cell between the composition comparisons: for any
`θ` as in `simplicialSpaceEtaleDegreeSquareCoherence`, the composite of the
inverse composition comparison for `dₙ, pₙ`, the comparison of `θ`, and the
composition comparison for `qₙ, d′ₙ` is an invertible 2-morphism `δₙ` between
the composed degreewise ringed-topos morphisms. -/
theorem simplicialSpaceEtaleDegreeRingedSquareIso
    {U V U' V' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (d : U ⟶ V) (d' : U' ⟶ V') (p : U' ⟶ U) (q : V' ⟶ V)
    (hw : p ≫ d = d' ≫ q) (n : SemiSimplexCategoryᵒᵖ) :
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
    let rdn := inducedEtaleRingedToposMorphism dn hVn hUn
    let rd'n := inducedEtaleRingedToposMorphism d'n hV'n hU'n
    let rpn := inducedEtaleRingedToposMorphism pn hUn hU'n
    let rqn := inducedEtaleRingedToposMorphism qn hVn hV'n
    let s₁ := etaleRingedToposCompositionIso dn pn hVn hUn hU'n
    let s₂ := etaleRingedToposCompositionIso qn d'n hVn hV'n hU'n
    ∀ (θ : Sheaf.RingedToposMorphism.Iso
          (inducedEtaleRingedToposMorphism f₁ hVn hU'n)
          (inducedEtaleRingedToposMorphism f₂ hVn hU'n)),
      ∃ (δn : Sheaf.RingedToposMorphism.Iso (rdn.comp rpn) (rqn.comp rd'n)),
        ∀ A : Sheaf (etaleTopology (ofAlgSpace (V.obj n)).toSchPseudofunctor) (Type (u + 1)),
          δn.toGeometricIso.alpha.hom.app A =
            s₁.toGeometricIso.alpha.inv.app A ≫
            θ.toGeometricIso.alpha.hom.app A ≫
            s₂.toGeometricIso.alpha.hom.app A := by
  intro hUn hVn hU'n hV'n dn d'n pn qn hwn f₁ f₂ rdn rd'n rpn rqn s₁ s₂ θ
  refine ⟨(ringedToposIsoSymm s₁).trans (θ.trans s₂), fun A => ?_⟩
  simp [Sheaf.RingedToposMorphism.Iso.trans_alpha,
    (Sheaf.RingedToposMorphism.geometricIsoFromInverseImage_projections
      s₁.toGeometricIso.alpha.symm).1]

/-- For a strictly commuting square of semisimplicial algebraic spaces, suppose that
at every degree the cotangent base-change map for the degreewise witnesses
`βₙ, θₙ, δₙ` supplied by `simplicialSpaceEtaleDegreeSquareCoherence` and
`simplicialSpaceEtaleDegreeRingedSquareIso` is invertible. Then the total-site
cotangent base-change map is invertible: degree inclusions jointly detect
isomorphisms, on image charts `pullbackFunctor` and `structurePresheafMap` are
the degreewise pullback and function pullback, and Stacks Project Lemma 92.18.3
(Tag 08SV) then identifies inverse images of cotangent complexes on each degree
topos. -/
@[blueprint "simplicial_cotangent_base_change_of_levelwise"]
theorem simplicialCotangentBaseChange_isIso_of_levelwise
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
      [HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (ringCatSheaf
          (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)))]
      [HasDerivedCategory.{u + 1}
        (SheafOfModules.{u + 1} (ringCatSheaf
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
        eqToIso (congrArg (fun k : U'.obj n ⟶ V.obj n => SpaceMap k) hwn) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp
          (d'.app n).hom (q.app n).hom
      let rdn := inducedEtaleRingedToposMorphism dn hVn hUn
      let rd'n := inducedEtaleRingedToposMorphism d'n hV'n hU'n
      let rpn := inducedEtaleRingedToposMorphism pn hUn hU'n
      let rqn := inducedEtaleRingedToposMorphism qn hVn hV'n
      let s₁ := etaleRingedToposCompositionIso dn pn hVn hUn hU'n
      let s₂ := etaleRingedToposCompositionIso qn d'n hVn hV'n hU'n
      ∃ (δn : Sheaf.RingedToposMorphism.Iso (rdn.comp rpn) (rqn.comp rd'n)),
        ∃ (θ : Sheaf.RingedToposMorphism.Iso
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
        IsIso (ringedToposCotangentBaseChange.{u + 1} rdn rd'n rqn rpn δn)) :
    IsIso (ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p) δ) := by
  have happ : ∀ {E : Type (u + 1)} [Category.{u + 1} E] {J : GrothendieckTopology E}
      {R : Sheaf J RingCat.{u + 1}} [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} R)]
      {X Y : DerivedCategory (SheafOfModules.{u + 1} R)} (φ : X ⟶ Y), IsIso φ →
      ∀ (j : ℤ) (V : E), IsIso
        (((HomologicalComplexUpToQuasiIso.homologyFunctor (SheafOfModules.{u + 1} R)
            (ComplexShape.up ℤ) j).map φ).val.app (op V)) := by
    intro E _ J R _ X Y φ hφ j V
    haveI := hφ
    have hi : IsIso ((HomologicalComplexUpToQuasiIso.homologyFunctor (SheafOfModules.{u + 1} R)
        (ComplexShape.up ℤ) j).map φ) := Functor.map_isIso _ φ
    haveI : IsIso ((HomologicalComplexUpToQuasiIso.homologyFunctor (SheafOfModules.{u + 1} R)
        (ComplexShape.up ℤ) j).map φ).val :=
      (isIso_iff_of_reflects_iso _ (SheafOfModules.forget R)).mpr hi
    refine ⟨(CategoryTheory.inv
      ((HomologicalComplexUpToQuasiIso.homologyFunctor (SheafOfModules.{u + 1} R)
        (ComplexShape.up ℤ) j).map φ).val).app (op V), ?_, ?_⟩
    · rw [← PresheafOfModules.comp_app, CategoryTheory.IsIso.hom_inv_id]
      rfl
    · rw [← PresheafOfModules.comp_app, CategoryTheory.IsIso.inv_hom_id]
      rfl
  rw [DerivedCategory.isIso_iff]
  intro i
  apply SimplicialSpaceEtaleSite.isIso_of_forall_degreeInclusion_isIso_app
  intro n W
  letI := derivedSheafLocallySmall
    (ringCatSheaf (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor))
  letI : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  letI := derivedSheafLocallySmall
    (ringCatSheaf (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor))
  letI : HasDerivedCategory.{u + 1}
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor))) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  obtain ⟨δn, θ, β, hβ, hθ, hδn, hiso⟩ := hlevel n
  obtain ⟨eR, e₁, e₂, heq⟩ := simplicialCotangentBaseChangeChartCompat
    d d' p q hw δ hδ n δn θ β hβ hθ hδn i W
  let dn : (ofAlgSpace (U.obj n)).toSchPseudofunctor ⟶
      (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (d.app n)
  let d'n : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
      (ofAlgSpace (V'.obj n)).toSchPseudofunctor := SpaceMap (d'.app n)
  let pn : (ofAlgSpace (U'.obj n)).toSchPseudofunctor ⟶
      (ofAlgSpace (U.obj n)).toSchPseudofunctor := SpaceMap (p.app n)
  let qn : (ofAlgSpace (V'.obj n)).toSchPseudofunctor ⟶
      (ofAlgSpace (V.obj n)).toSchPseudofunctor := SpaceMap (q.app n)
  let rdn : Sheaf.RingedToposMorphism
      (structureSheafCommRing (ofAlgSpace (V.obj n)).toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor) :=
    inducedEtaleRingedToposMorphism dn
      (algebraicSpace_isDeligneMumford (V.obj n))
      (algebraicSpace_isDeligneMumford (U.obj n))
  let rd'n : Sheaf.RingedToposMorphism
      (structureSheafCommRing (ofAlgSpace (V'.obj n)).toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :=
    inducedEtaleRingedToposMorphism d'n
      (algebraicSpace_isDeligneMumford (V'.obj n))
      (algebraicSpace_isDeligneMumford (U'.obj n))
  let rpn : Sheaf.RingedToposMorphism
      (structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor) :=
    inducedEtaleRingedToposMorphism pn
      (algebraicSpace_isDeligneMumford (U.obj n))
      (algebraicSpace_isDeligneMumford (U'.obj n))
  let rqn : Sheaf.RingedToposMorphism
      (structureSheafCommRing (ofAlgSpace (V.obj n)).toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace (V'.obj n)).toSchPseudofunctor) :=
    inducedEtaleRingedToposMorphism qn
      (algebraicSpace_isDeligneMumford (V.obj n))
      (algebraicSpace_isDeligneMumford (V'.obj n))
  haveI hdeg : IsIso (((HomologicalComplexUpToQuasiIso.homologyFunctor
        (SheafOfModules.{u + 1} (ringCatSheaf
          (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor)))
        (ComplexShape.up ℤ) i).map
      (ringedToposCotangentBaseChange.{u + 1} rdn rd'n rqn rpn δn)).val.app (op W)) :=
    happ _ hiso i W
  haveI hrestr : IsIso ((ModuleCat.restrictScalars eR.inv.hom).map
      (((HomologicalComplexUpToQuasiIso.homologyFunctor
          (SheafOfModules.{u + 1} (ringCatSheaf
            (structureSheafCommRing (ofAlgSpace (U'.obj n)).toSchPseudofunctor)))
          (ComplexShape.up ℤ) i).map
        (ringedToposCotangentBaseChange.{u + 1} rdn rd'n rqn rpn δn)).val.app (op W))) :=
    Functor.map_isIso _ _
  show IsIso (((HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).map
      (ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p)
        δ)).val.app (op ((SimplicialSpaceEtaleSite.degreeInclusion U' n).obj W)))
  haveI htot : IsIso ((((HomologicalComplexUpToQuasiIso.homologyFunctor _
        (ComplexShape.up ℤ) i).map
      (ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p)
        δ)).val.app (op ((SimplicialSpaceEtaleSite.degreeInclusion U' n).obj W))) ≫ e₂.hom) := by
    rw [← heq]
    infer_instance
  have hfin : IsIso ((((HomologicalComplexUpToQuasiIso.homologyFunctor _
        (ComplexShape.up ℤ) i).map
      (ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p)
        δ)).val.app (op ((SimplicialSpaceEtaleSite.degreeInclusion U' n).obj W))) ≫ e₂.hom ≫
      e₂.inv) := by
    rw [← Category.assoc]
    infer_instance
  simpa using hfin

end HodgeAtoms.Stack
