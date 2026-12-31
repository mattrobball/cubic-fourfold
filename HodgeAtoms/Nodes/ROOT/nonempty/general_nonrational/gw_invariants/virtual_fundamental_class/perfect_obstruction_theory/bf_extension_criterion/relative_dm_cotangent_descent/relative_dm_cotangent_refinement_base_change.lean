module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicial_cotangent_base_change_of_levelwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.relative_dm_cotangent_presentation_cech_target_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_etale_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.alg_space_cotangent_base_change_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_cartesian_flat_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.relative_dm_cotangent_flat_level_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_refinement_base_change.isTwoCartesianWithCell_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.stack_identity_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Bicategory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "EtaleRing" X:max =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

set_option hygiene false in
set_option quotPrecheck false in
/-- The structure ring of the total small étale site of the Čech presentation of an atlas. -/
local notation "CechRing" X:max hX:max a:max =>
  ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf
    (strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u})
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (SmoothAtlas.map a))
      (fun n => (relativeCechAlgebraicSpaceModels (IsDeligneMumford.isAlgebraicStack hX)
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (stackIdentity_isRepresentable X) a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels (IsDeligneMumford.isAlgebraicStack hX)
        (𝟙 (StackInGroupoids.toSchPseudofunctor X)) (stackIdentity_isRepresentable X) a n).1.2)))
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

set_option backward.isDefEq.respectTransparency false in
/-- For a flat refinement whose source chart is étale over the Cartesian chart
base change, the induced map of total Čech-site cotangent complexes is invertible.
At each Čech degree the level base map `q_n` is an iterated fibre product of copies of
the flat `P.baseMap`, hence flat; flatness of `q_n` gives Tor independence of `V'_n`
and `U_n` over `V_n` by Stacks Project Tag 08IP
(`AlgebraicGeometry.Space.torIndependent_of_isFlat_left` applied to `q_n` and `d_n`),
and Tag 09DL (`AlgebraicGeometry.Space.isIso_modelCotangentBaseChangeMap`, for the
Cartesian square) gives the level base-change isomorphism; the level lift to the Cartesian pullback is
factorwise induced by the étale atlas lift, hence étale, and Stacks Project Lemma
92.26.2 (Tag 08VE) (both vertical maps étale: the lift and the identity) gives
étale localization. The degree-n restrictions are the inverse images of the
morphisms `e_n^A` and `e_n^B` from the level ringed topoi to the total ringed
topoi for `A.source` and `B.source` (for the comparison `d ∘ p ≃ q ∘ d'`, i.e.
`p⁻¹ ∘ d⁻¹ ≃ d'⁻¹ ∘ q⁻¹` on inverse images); derived pullback along them
identifies the total polynomial-resolution complexes and the total base-change
map with the level ones by Stacks Project Tag 08SV, and the `e_n^B` jointly
detect isomorphisms, since every total object is a degree inclusion of a level
étale chart and isomorphisms are detected by cohomology sheaves and their sections. -/
@[blueprint "relative_dm_cotangent_refinement_base_change"]
theorem relativeDmCotangentRefinement_baseChange_isIso
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {A B : RelativeDmCotangentPresentation f}
    (P : RelativeDmCotangentPresentationMap (X := X) (S := S) (X' := X) (S' := S)
      A B (𝟙 X.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
      ((Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
        (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm))
    (hEtale : AlgebraicGeometry.Etale
      (pullback.lift P.sourceMap B.chartMap P.chartsComm))
    [AlgebraicGeometry.Flat P.baseMap]
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (CechRing X hX A.source))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (CechRing X hX B.source))] :
    let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
    let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
    let hIdX := stackIdentity_isRepresentable X
    let hIdS := stackIdentity_isRepresentable S
    let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) idX).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) idX).symm
    let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) idS).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) idS).symm
    let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
    let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX.isAlgebraicStack
      idX idX hIdX hIdX idX idX cellX A.source B.source P.sourceMap P.sourceComm
    let q := relativeCechSquareSourceMap hS hS idS idS hIdS hIdS idS idS cellS
      A.base B.base P.baseMap P.baseComm
    let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
    let d' := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
      hIdS hIdX f f cellF B.base B.source B.chartMap B.chartComm
    let H := P.totalSquares hX hX hS hS
    IsIso (ringedToposCotangentBaseChange.{u + 1} (Ringed d) (Ringed d') (Ringed q) (Ringed p)
      H.1.choose_spec.choose) := by
  have hEtaleOverCartesianChartPullback := hEtale
  have hFlatTargetRefinement : AlgebraicGeometry.Flat P.baseMap := inferInstance
  have hFlatLevelAtlas : AlgebraicGeometry.Flat P.baseMap := hFlatTargetRefinement
  have hEtaleLevelAtlas : AlgebraicGeometry.Etale
      (pullback.lift P.sourceMap B.chartMap P.chartsComm) :=
    hEtaleOverCartesianChartPullback
  -- Identity square is 2-Cartesian; use it for level étaleness.
  let eId : (𝟙 X.toSchPseudofunctor) ≫ f ≅ f ≫ (𝟙 S.toSchPseudofunctor) :=
    (Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
      (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm
  have hcart : HodgeAtoms.IsTwoCartesianWithCell f (𝟙 S.toSchPseudofunctor)
      (𝟙 X.toSchPseudofunctor) f eId :=
    HodgeAtoms.isTwoCartesianWithCell_identity f
  let diagram (Z : StackInGroupoids.{u}) (hZ : IsAlgebraicStack Z)
      (att : SmoothAtlas Z.toSchPseudofunctor) :
      SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u} :=
    let idZ : Z.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := 𝟙 _
    let models := relativeCechAlgebraicSpaceModels hZ idZ (stackIdentity_isRepresentable Z) att
    strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) idZ att.map)
      (fun n => (models n).1.1) (fun n => (models n).1.2)
  let idX : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor := 𝟙 _
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable X
  let hIdS := stackIdentity_isRepresentable S
  let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) idX).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) idX).symm
  let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) idS).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) idS).symm
  let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) f).symm
  let p := relativeCechSquareSourceMap hX.isAlgebraicStack hX.isAlgebraicStack
    idX idX hIdX hIdX idX idX cellX A.source B.source P.sourceMap P.sourceComm
  let q := relativeCechSquareSourceMap hS hS idS idS hIdS hIdS idS idS cellS
    A.base B.base P.baseMap P.baseComm
  let d := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
    hIdS hIdX f f cellF A.base A.source A.chartMap A.chartComm
  let d' := relativeCechSquareSourceMap hS hX.isAlgebraicStack idS idX
    hIdS hIdX f f cellF B.base B.source B.chartMap B.chartComm
  let H := P.totalSquares hX hX hS hS
  -- Use the chosen witness so eqToIso in hδ matches hw definitionally.
  have hw : p ≫ d = d' ≫ q := H.1.choose
  let δ := H.1.choose_spec.choose
  have hδ : δ.toGeometricIso.beta =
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
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (d' ≫ q)).1).symm :=
    H.1.choose_spec.choose_spec
  refine simplicialCotangentBaseChange_isIso_of_levelwise d d' p q hw δ hδ ?_
  intro n _ _
  dsimp only
  have hwn : p.app n ≫ d.app n = d'.app n ≫ q.app n :=
    congrArg (fun m => m.app n) hw
  let en := CategoryTheory.Pseudofunctor.ofPresheafMapCompIsoOfEq
    (congrArg (fun k : _ ⟶ _ => InducedCategory.Hom.hom k) hwn)
  let U₀ := (diagram X hX.isAlgebraicStack A.source).obj n
  let V₀ := (diagram S hS A.base).obj n
  let U'₀ := (diagram X hX.isAlgebraicStack B.source).obj n
  let V'₀ := (diagram S hS B.base).obj n
  let hU₀ := algebraicSpace_isDeligneMumford U₀
  let hV₀ := algebraicSpace_isDeligneMumford V₀
  let hU'₀ := algebraicSpace_isDeligneMumford U'₀
  let hV'₀ := algebraicSpace_isDeligneMumford V'₀
  let θ := etaleRingedToposTwoCellIso hV₀ hU'₀ en
  obtain ⟨β, hβ, hθ⟩ := etaleRingedToposTwoCellIso_toGeometricIso hV₀ hU'₀ en
  obtain ⟨δn, hδn⟩ := simplicialSpaceEtaleDegreeRingedSquareIso d d' p q hw n θ
  refine ⟨δn, θ, β, hβ, congrArg (fun e => e.alpha) hθ, hδn, ?_⟩
  let Z₀ : AlgSpace.{u} :=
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
      (SheafOfModules.{u + 1} (ringCatSheaf
        (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor))) := by
    let RZ := ringCatSheaf (structureSheafCommRing (ofAlgSpace Z₀).toSchPseudofunctor)
    let MZ := SheafOfModules.{u + 1} RZ
    let _ := derivedSheafLocallySmall RZ
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso MZ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard MZ))
  let hZ₀ := algebraicSpace_isDeligneMumford Z₀
  let dm : (ofAlgSpace U₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor :=
    SpaceMap (d.app n)
  let d'm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
    SpaceMap (d'.app n)
  let qm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V₀).toSchPseudofunctor :=
    SpaceMap (q.app n)
  let gZm : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
    SpaceMap gZ
  let pr1m : (ofAlgSpace Z₀).toSchPseudofunctor ⟶ (ofAlgSpace U₀).toSchPseudofunctor :=
    SpaceMap pr1
  let liftm : (ofAlgSpace U'₀).toSchPseudofunctor ⟶ (ofAlgSpace Z₀).toSchPseudofunctor :=
    SpaceMap liftHom
  let idm : (ofAlgSpace V'₀).toSchPseudofunctor ⟶ (ofAlgSpace V'₀).toSchPseudofunctor :=
    SpaceMap (𝟙 V'₀)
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
      exact ⟨R, πE, @AlgebraicGeometry.instFlatOfSmooth _ _ _ hsm⟩⟩
  have hπ'Smooth : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth)
      (relativeCechSourceAugmentation hS idS hIdS B.base n) :=
    relativeDmCotangentPresentation_cechTarget_smooth hS B.base n
  have hidFlat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) idS := by
    have hSm := stackIdentity_isRepresentableWithSmooth S
    refine ⟨hSm.1, hSm.2.1, fun T t => ?_⟩
    obtain ⟨R, πE, hsm⟩ := hSm.2.2 T t
    exact ⟨R, πE, @AlgebraicGeometry.instFlatOfSmooth _ _ _ hsm⟩
  -- For the identity square, h = id_S, so aug' ≫ h = aug' ≫ id.
  have hπ'Flat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)
      ((relativeCechSourceAugmentation hS idS hIdS B.base n).vcomp idS) :=
    compositionRepresentable_of_comp
      (fun k l (hk : AlgebraicGeometry.Smooth k) (hl : AlgebraicGeometry.Flat l) => by
        have := hk
        have := hl
        exact AlgebraicGeometry.Flat.comp k l)
      _ idS hπ'Smooth hidFlat
  have hqCell : Nonempty (qm ≫ relativeCechSourceAugmentation hS idS hIdS A.base n ≅
      (relativeCechSourceAugmentation hS idS hIdS B.base n).vcomp idS) :=
    ⟨relativeCechSquareSourceAugmentationCell hS hS idS idS hIdS hIdS idS idS cellS
      A.base B.base P.baseMap P.baseComm n⟩
  have iso1 := algSpaceCotangentBaseChange_isIso_of_cartesian_flatCharts
    (f := f) hX hS (d.app n) gZ pr1 (q.app n) hw1 hcartZ
    (relativeCechSourceAugmentation hS idS hIdS A.base n)
    ((relativeCechSourceAugmentation hS idS hIdS B.base n).vcomp idS)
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
    relativeDmCotangentFlat_level_etale hX.isAlgebraicStack hX.isAlgebraicStack
      hS hS hcart P n hwn
  have iso2 := algSpaceCotangentBaseChange_isIso_of_etale_lift
    gZ (d'.app n) liftHom (𝟙 V'₀) hw2 rfl hliftHom δ₂ hδ₂
  exact algSpaceCotangentBaseChange_isIso_of_paste
    (d.app n) gZ (d'.app n) pr1 (q.app n) liftHom (𝟙 V'₀) (p.app n)
    hw1 hw2 hp_eq (q.app n) (Category.id_comp (q.app n)).symm hwn
    δ₁ hδ₁ δ₂ hδ₂ iso1 iso2 δn hδn

end HodgeAtoms.Stack
