module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicial_cotangent_base_change_of_levelwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_target_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_etale_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.representable_flat_of_flat_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_cartesian_flat_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.relative_dm_cotangent_flat_level_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For a compatible presentation square over a flat representable 2-Cartesian
square of stacks, whose base map is flat and whose induced map to the Cartesian
pullback of the source chart map is étale, the cotangent base-change map on the
total Čech étale sites is invertible. The 2-Cartesian and flat hypotheses are
what make the corresponding level assertions at every Čech degree true. -/
@[blueprint "relative_dm_cotangent_flat_total_base_change"]
theorem relativeDmCotangentFlatTotalBaseChange_isIso
    {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (hrep : IsRepresentableWith (fun _ _ _ => True) h)
    (hflat : IsFlatMorphismDMStacks h ∨
      IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h)
    (hcart : HodgeAtoms.IsTwoCartesianWithCell f h g f' e)
    (P : RelativeDmCotangentPresentationMap A A' g h e)
    (hEtale : AlgebraicGeometry.Etale
      (pullback.lift P.sourceMap A'.chartMap P.chartsComm))
    [AlgebraicGeometry.Flat P.baseMap]
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S') :
    P.TotalBaseChangeIsIso hX hX' hS hS' := by
  have hhFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) h :=
    hflat.elim (representableFlat_of_isFlatMorphismDMStacks hrep) id
  let diagram (Z : StackInGroupoids.{u}) (hZ : IsAlgebraicStack Z)
      (att : SmoothAtlas Z.toSchPseudofunctor) :
      SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
    let idZ : Z.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := 𝟙 _
    let models := relativeCechAlgebraicSpaceModels hZ idZ (stackIdentity_isRepresentable Z) att
    strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) idZ att.map)
      (fun n => (models n).1.1) (fun n => (models n).1.2)
  let R₁ := TauCeti.SheafOfModules.ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram X hX.isAlgebraicStack A.source))
  let M₁ := SheafOfModules.{u + 1} R₁
  let _ := derivedSheafLocallySmall R₁
  let _ : HasDerivedCategory.{u + 1} M₁ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₁ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₁))
  let R₂ := TauCeti.SheafOfModules.ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (diagram X' hX'.isAlgebraicStack A'.source))
  let M₂ := SheafOfModules.{u + 1} R₂
  let _ := derivedSheafLocallySmall R₂
  let _ : HasDerivedCategory.{u + 1} M₂ :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso M₂ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard M₂))
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idX' : X'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := 𝟙 _
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let idS' : S'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let hIdX' := stackIdentity_isRepresentable X'
  let hIdS := stackIdentity_isRepresentable S
  let hIdS' := stackIdentity_isRepresentable S'
  let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) g).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).symm
  let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) h).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) h).symm
  let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
  let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f').trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f').symm
  let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX'.isAlgebraicStack
    idX idX' hIdX hIdX' g g cellX A.source A'.source P.sourceMap P.sourceComm
  let q := relativeCechSquareSourceMap hS hS' idS idS' hIdS hIdS' h h cellS
    A.base A'.base P.baseMap P.baseComm
  let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
    hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
  let d' := relativeCechSquareSourceMap hS' hX'.isAlgebraicStack idS' idX'
    hIdS' hIdX' f' f' cellF' A'.base A'.source A'.chartMap A'.chartComm
  have hw : p ≫ d = d' ≫ q := by
    rcases (P.totalSquares hX hX' hS hS').1 with ⟨w, _⟩
    exact w
  unfold RelativeDmCotangentPresentationMap.TotalBaseChangeIsIso
  dsimp only
  refine simplicialCotangentBaseChange_isIso_of_levelwise d d' p q hw _ ?_ ?_
  · exact (CategoryTheory.conjugateIsoEquiv _ _).apply_symm_apply _
  · intro n _ _
    dsimp only
    have hwn : p.app n ≫ d.app n = d'.app n ≫ q.app n :=
      congrArg (fun m => m.app n) hw
    let en := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
      (congrArg (fun k : _ ⟶ _ => InducedCategory.Hom.hom k) hwn)
    let U₀ := (diagram X hX.isAlgebraicStack A.source).obj n
    let V₀ := (diagram S hS A.base).obj n
    let U'₀ := (diagram X' hX'.isAlgebraicStack A'.source).obj n
    let V'₀ := (diagram S' hS' A'.base).obj n
    let hU₀ := algebraicSpace_isDeligneMumford U₀
    let hV₀ := algebraicSpace_isDeligneMumford V₀
    let hU'₀ := algebraicSpace_isDeligneMumford U'₀
    let hV'₀ := algebraicSpace_isDeligneMumford V'₀
    let θ := etaleRingedToposTwoCellIso hV₀ hU'₀ en
    obtain ⟨β, hβ, hθ⟩ := etaleRingedToposTwoCellIso_toGeometricIso hV₀ hU'₀ en
    obtain ⟨δn, hδn⟩ := simplicialSpaceEtaleDegreeRingedSquareIso d d' p q hw n θ
    refine ⟨δn, θ, β, hβ, congrArg (fun e => e.alpha) hθ, hδn, ?_⟩
    let Z₀ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
      ⟨pullback (d.app n).hom (q.app n).hom,
        isAlgebraicSpace_pullback (d.app n).hom (q.app n).hom
          U₀.property V'₀.property V₀.property⟩
    let pr1 : Z₀ ⟶ U₀ := ObjectProperty.homMk (pullback.fst (d.app n).hom (q.app n).hom)
    let gZ : Z₀ ⟶ V'₀ := ObjectProperty.homMk (pullback.snd (d.app n).hom (q.app n).hom)
    let liftHom : U'₀ ⟶ Z₀ := ObjectProperty.homMk
      (pullback.lift (p.app n).hom (d'.app n).hom (congrArg InducedCategory.Hom.hom hwn))
    have hw1 : pr1 ≫ d.app n = gZ ≫ q.app n :=
      InducedCategory.hom_ext pullback.condition
    have hw2raw : liftHom ≫ gZ = d'.app n :=
      InducedCategory.hom_ext (pullback.lift_snd _ _ _)
    have hw2 : liftHom ≫ gZ = d'.app n ≫ 𝟙 V'₀ :=
      hw2raw.trans (Category.comp_id _).symm
    have hp_eq : p.app n = liftHom ≫ pr1 :=
      (InducedCategory.hom_ext (pullback.lift_fst _ _ _)).symm
    have hcartZ : IsPullback pr1.hom gZ.hom (d.app n).hom (q.app n).hom :=
      IsPullback.of_hasPullback (d.app n).hom (q.app n).hom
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
    let dm : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (d.app n).hom
    let d'm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (d'.app n).hom
    let qm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (q.app n).hom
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
    obtain ⟨hπSmooth, r, hr, hrSnd⟩ :=
      relativeDmCotangentPresentation_cechLevel_etale hX hS A n
    have hπFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)
        (relativeCechSourceAugmentation hS idS hIdS A.base n) :=
      ⟨hπSmooth.1, hπSmooth.2.1, fun T t => by
        obtain ⟨R, πE, hsm⟩ := hπSmooth.2.2 T t
        exact ⟨R, πE, by have := hsm; infer_instance⟩⟩
    have hπ'Smooth : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
        (relativeCechSourceAugmentation hS' idS' hIdS' A'.base n) :=
      relativeDmCotangentPresentation_cechTarget_smooth hS' A'.base n
    have hπ'Flat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)
        ((relativeCechSourceAugmentation hS' idS' hIdS' A'.base n).vcomp h) :=
      compositionRepresentable_of_comp
        (fun k l hk hl => by have := hk; have := hl; infer_instance)
        _ h hπ'Smooth hhFlat
    have hqCell : Nonempty (qm ≫ relativeCechSourceAugmentation hS idS hIdS A.base n ≅
        (relativeCechSourceAugmentation hS' idS' hIdS' A'.base n).vcomp h) :=
      ⟨relativeCechSquareSourceAugmentationCell hS hS' idS idS' hIdS hIdS' h h cellS
        A.base A'.base P.baseMap P.baseComm n⟩
    have iso1 := algSpaceCotangentBaseChange_isIso_of_cartesian_flatCharts
      (f := f) hX hS (d.app n) gZ pr1 (q.app n) hw1 hcartZ
      (relativeCechSourceAugmentation hS idS hIdS A.base n)
      ((relativeCechSourceAugmentation hS' idS' hIdS' A'.base n).vcomp h)
      hπFlat hπ'Flat hqCell r hr hrSnd δ₁ hδ₁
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
    have hliftHom : IsEtaleSpaceHom liftHom :=
      relativeDmCotangentFlat_level_etale hX.isAlgebraicStack hX'.isAlgebraicStack
        hS hS' hcart P n hwn
    have iso2 := algSpaceCotangentBaseChange_isIso_of_etale_lift
      gZ (d'.app n) liftHom (𝟙 V'₀) hw2 rfl hliftHom δ₂ hδ₂
    exact algSpaceCotangentBaseChange_isIso_of_paste
      (d.app n) gZ (d'.app n) pr1 (q.app n) liftHom (𝟙 V'₀) (p.app n)
      hw1 hw2 hp_eq (q.app n) (Category.id_comp (q.app n)).symm hwn
      δ₁ hδ₁ δ₂ hδ₂ iso1 iso2 δn hδn

end HodgeAtoms.Stack
