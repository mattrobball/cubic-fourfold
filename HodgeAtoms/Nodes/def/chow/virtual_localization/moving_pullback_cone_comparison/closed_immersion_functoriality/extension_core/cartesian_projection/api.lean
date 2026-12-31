module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.assembly
import all HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cartesian_projection
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cartesian_projection
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cech_square
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.cotangent_cone_model.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.counit_full
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.global_model
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.descended_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ringed_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmCotangentPresentationIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.closed_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.immersion_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.reflect_epi_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.etale_to_stack_module.ringed_iso_formal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.dm_cotangent_presentation_cube_cell_eq
public noncomputable section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Bicategory TauCeti.AlgebraicGeometry CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism
open SimplicialSpaceEtaleSite
open scoped Bicategory Pseudofunctor.StrongTrans
universe u
local notation "R" a:arg => ringedToposMorphism a (pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in local notation "unitCell" f:arg =>
  (Bicategory.rightUnitor (B := SchPseudofunctor) f).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor) f).symm
attribute [local irreducible] ringedInverseImage relativeCechDiagram relativeCechAlgebraicSpaceModels strictifyRepresentedDiagram SimplicialSpaceEtaleSite.pullbackFunctor relativeCotangentAugmentation inducedEtaleRingedToposMorphism SimplicialSpaceEtaleSite.ringedToposMorphism SimplicialSpaceEtaleSite.structureSheaf
attribute [local instance] CategoryTheory.uliftCategory
local notation "SM" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
set_option quotPrecheck false in
local notation "ev" W:arg F:arg => Cat.Hom.toFunctor ((F).app ⟨W⟩)
local notation "cell" W:arg e:arg => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨W⟩)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open TauCeti.SheafOfModules (ringCatSheaf)
open CochainComplex DerivedCategory
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] _root_.Child1 cechSiteHasDerivedCategory
set_option quotPrecheck false in
local notation "Mod₀(" Y ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor Y)))
set_option cleanup.letToHave false in
theorem coneSpecialization_chartComparison
    {X U Y V S T : StackInGroupoids.{0}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {u₀ : U.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {y : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {v : V.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {B : RelativeDmCotangentPresentation u₀}
    {C : RelativeDmCotangentPresentation y} {D : RelativeDmCotangentPresentation v}
    (i : U.toSchPseudofunctor ⟶ X.toSchPseudofunctor) (j : V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (k : T.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h : V.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
    {ei : i ≫ f ≅ u₀}
    {ej : j ≫ y ≅ v}
    {eg : g ≫ f ≅ y ≫ k}
    {eh : h ≫ u₀ ≅ v ≫ k}
    (I : RelativeDmCotangentPresentationMap A B (i) (𝟙 S.toSchPseudofunctor) (ei ≪≫ (ρ_ u₀).symm))
    (J : RelativeDmCotangentPresentationMap C D (j) (𝟙 T.toSchPseudofunctor) (ej ≪≫ (ρ_ v).symm))
    (G : RelativeDmCotangentPresentationMap A C g k eg)
    (rx : h ≫ i ≅ j ≫ g)
    (H : RelativeDmCotangentPresentationMap B D h k eh)
    (hi : HodgeAtoms.Stack.IsClosedImmersion i) (hj : HodgeAtoms.Stack.IsClosedImmersion j)
    (hc : IsTwoCartesian B.source.map (schemeStackMap I.sourceMap) i A.source.map)
    (hcJ : IsTwoCartesian D.source.map (schemeStackMap J.sourceMap) j C.source.map)
    (wSrc : SM H.sourceMap ≫ SM I.sourceMap ≅ SM J.sourceMap ≫ SM G.sourceMap)
    (rb : SM H.baseMap ≫ SM I.baseMap ≅ SM J.baseMap ≫ SM G.baseMap)
    (E : H.sourceMap ≫ I.sourceMap = J.sourceMap ≫ G.sourceMap)
    (_E' : H.baseMap ≫ I.baseMap = J.baseMap ≫ G.baseMap)
    (hsr : ∀ (W : Scheme.{0}ᵒᵖ) (x : (schemeStack D.source.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W I.sourceComm).hom.app ((ev W (SM H.sourceMap)).obj x) ≫
        (ev W i).map ((cell W H.sourceComm).hom.app x) ≫ (cell W rx).hom.app ((ev W D.source.map).obj x) =
      (ev W A.source.map).map ((cell W wSrc).hom.app x) ≫
        (cell W G.sourceComm).hom.app ((ev W (SM J.sourceMap)).obj x) ≫
        (ev W g).map ((cell W J.sourceComm).hom.app x))
    (hba : ∀ (W : Scheme.{0}ᵒᵖ) (n : (schemeStack D.base.U).toSchPseudofunctor.obj ⟨W⟩),
      (cell W H.baseComm).inv.app n ≫ (cell W I.baseComm).inv.app ((ev W (SM H.baseMap)).obj n) ≫
        (ev W A.base.map).map ((cell W rb).hom.app n) =
      (ev W k).map ((cell W J.baseComm).inv.app n) ≫
        (cell W G.baseComm).inv.app ((ev W (SM J.baseMap)).obj n))
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hY : IsDeligneMumford Y) (hV : IsDeligneMumford V)
    (hS : IsAlgebraicStack S) (hT : IsAlgebraicStack T) :
    let PI : RelativeDmCotangentPresentation i := ⟨A.source, B.source, I.sourceMap, I.sourceComm,
      etaleCover_of_closedCartesian i hi A.source.map B.source.map (schemeStackMap I.sourceMap) I.sourceComm hc⟩
    let PJ : RelativeDmCotangentPresentation j := ⟨C.source, D.source, J.sourceMap, J.sourceComm,
      etaleCover_of_closedCartesian j hj C.source.map D.source.map (schemeStackMap J.sourceMap) J.sourceComm hcJ⟩
    let pH := relativeCechSquareSourceMap hU.isAlgebraicStack hV.isAlgebraicStack (𝟙 U.toSchPseudofunctor) (𝟙 V.toSchPseudofunctor)
      (stackIdentity_isRepresentable U) (stackIdentity_isRepresentable V) h h (unitCell h)
      B.source D.source H.sourceMap H.sourceComm
    let ηI := inducedEtaleRingedToposMorphism i hX hU
    let ηJ := inducedEtaleRingedToposMorphism j hY hV
    let ηG := inducedEtaleRingedToposMorphism g hX hY
    let ηH := inducedEtaleRingedToposMorphism h hU hV
    let top : RingedToposMorphism.Iso (ηI.comp ηH) (ηG.comp ηJ) := (ringedToposIsoSymm (etaleRingedToposCompositionIso i h hX hU hV)).trans
      ((etaleRingedToposTwoCellIso (f := h ≫ i) (g := j ≫ g) hX hV rx).trans (etaleRingedToposCompositionIso g j hX hY hV))
    let θ := ringedToposDerivedPullbackSquareIso.{1} ηI ηJ ηG ηH top
    let F := modulePullback.{1} _ _ ηH
    let G₂ := dmStackDerivedPullback h hU hV
    letI := (modulePullback_preserves_kflat_and_quasi_iso.{1} _ _ ηH).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso.{1} _ _ (R pH)).choose
    let R₂ := F.mapHomologicalComplex (ComplexShape.up ℤ)
    IsIso (ringedToposPullbackCochainComparison.{1} _ _ (R pH)) →
    ∀ (ι : Q ⋙ G₂ ≅ R₂ ⋙ Q), ι.hom = ringedToposPullbackCochainComparison.{1} _ _ ηH →
    ∀ {K₀ L₀ : CochainComplex Mod₀(U) ℤ} {K₁ L₁ : CochainComplex Mod₀(V) ℤ}
      (l : K₀ ⟶ L₀) (x : Q.obj K₀ ≅ (dmStackDerivedPullback i hX hU).obj (A.cotangentObject hX hS))
      (z : Q.obj L₀ ≅ B.cotangentObject hU hS)
      (π : Q.obj (mappingCone l) ⟶ PI.cotangentObject hU hX.isAlgebraicStack)
      (l' : K₁ ⟶ L₁) (x' : Q.obj K₁ ≅ (dmStackDerivedPullback j hY hV).obj (C.cotangentObject hY hT))
      (z' : Q.obj L₁ ≅ D.cotangentObject hV hT)
      (π' : Q.obj (mappingCone l') ⟶ PJ.cotangentObject hV hY.isAlgebraicStack),
    RelativeDmCotangentPresentationMap.ConeModel hU hX hS i hi ei A B I hc l x z π →
    RelativeDmCotangentPresentationMap.ConeModel hV hY hT j hj ej C D J hcJ l' x' z' π' →
    ∃ c, CoherentConeMap (R₂.map l) l'
      ((ι.app K₀).inv ≫ G₂.map x.hom ≫
        (θ.inv.app (A.cotangentObject hX hS) ≫
          (dmStackDerivedPullback j hY hV).map (RelativeDmCotangentDescent hX hY hS hT f y g k eg A C).val) ≫ x'.inv)
      ((ι.app L₀).inv ≫ G₂.map z.hom ≫
        (RelativeDmCotangentDescent hU hV hS hT u₀ v h k eh B D).val ≫ z'.inv) c ∧
      c ≫ π' = Q.map (mappingCone.mapHomologicalComplexIso l F).inv ≫ (ι.app (mappingCone l)).inv ≫
        G₂.map π ≫ (RelativeDmCotangentDescent hU hV hX.isAlgebraicStack hY.isAlgebraicStack i j h g rx PI PJ).val := by
  intro PI PJ pH ηI ηJ ηG ηH top θ F G₂ R₂ his ι hι K₀ L₀ K₁ L₁ l x z π l' x' z' π' mi mj
  refine (coneSpecialization_cechSquare i j k g h I J G rx H hi hj hc hcJ wSrc rb E _E' hsr hba
    hX hU hY hV hS hT).elim fun hcoh he => ?_
  let K : RelativeDmCotangentPresentationMap PI PJ h g rx :=
    ⟨H.sourceMap, G.sourceMap, H.sourceComm, G.sourceComm, E, hcoh⟩
  let tI := (I.totalSquares hX hU hS hS).2
  let tJ := (J.totalSquares hY hV hT hT).2
  let tG := (G.totalSquares hX hY hS hT).2
  let tH := (H.totalSquares hU hV hS hT).2
  let cI := tI.choose_spec.choose_spec.choose
  let cJ := tJ.choose_spec.choose_spec.choose
  let cG := tG.choose_spec.choose_spec.choose
  let cH := tH.choose_spec.choose_spec.choose
  refine (dmCotangentPresentationMap_cube_cell_eq hU hX hV hY K
    tI.choose_spec.choose tJ.choose_spec.choose tG.choose_spec.choose
    cI (ringedToposIsoSymm cI) cJ (ringedToposIsoSymm cJ) cG
    (ringedToposIsoSymm_alpha _) (ringedToposIsoSymm_alpha _) tI.choose_spec.choose_spec.choose_spec
    tJ.choose_spec.choose_spec.choose_spec tG.choose_spec.choose_spec.choose_spec).elim fun cube paste => ?_
  let b := 𝟙 S.toSchPseudofunctor
  let hs := stackIdentity_isRepresentable S
  let b' := 𝟙 T.toSchPseudofunctor
  let ht := stackIdentity_isRepresentable T
  let pI := relativeCechSquareSourceMap hX.isAlgebraicStack hU.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 U.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable U) i i (unitCell i)
    A.source B.source I.sourceMap I.sourceComm
  let pJ := relativeCechSquareSourceMap hY.isAlgebraicStack hV.isAlgebraicStack (𝟙 Y.toSchPseudofunctor) (𝟙 V.toSchPseudofunctor)
    (stackIdentity_isRepresentable Y) (stackIdentity_isRepresentable V) j j (unitCell j)
    C.source D.source J.sourceMap J.sourceComm
  let pG := relativeCechSquareSourceMap hX.isAlgebraicStack hY.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (𝟙 Y.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) (stackIdentity_isRepresentable Y) g g (unitCell g)
    A.source C.source G.sourceMap G.sourceComm
  let qI := relativeCechSquareSourceMap hS hS b b hs hs b b (unitCell b) A.base B.base I.baseMap I.baseComm
  let qJ := relativeCechSquareSourceMap hT hT b' b' ht ht b' b' (unitCell b') C.base D.base J.baseMap J.baseComm
  let qG := relativeCechSquareSourceMap hS hT b b' hs ht k k (unitCell k) A.base C.base G.baseMap G.baseComm
  let qH := relativeCechSquareSourceMap hS hT b b' hs ht k k (unitCell k) B.base D.base H.baseMap H.baseComm
  let dA := relativeCechSquareSourceMap hS hX.isAlgebraicStack b (𝟙 _) hs (stackIdentity_isRepresentable _)
    f f (unitCell f) A.base A.source A.chartMap A.chartComm
  let dB := relativeCechSquareSourceMap hS hU.isAlgebraicStack b (𝟙 _) hs (stackIdentity_isRepresentable _)
    u₀ u₀ (unitCell u₀) B.base B.source B.chartMap B.chartComm
  let dC := relativeCechSquareSourceMap hT hY.isAlgebraicStack b' (𝟙 _) ht (stackIdentity_isRepresentable _)
    y y (unitCell y) C.base C.source C.chartMap C.chartComm
  let dD := relativeCechSquareSourceMap hT hV.isAlgebraicStack b' (𝟙 _) ht (stackIdentity_isRepresentable _)
    v v (unitCell v) D.base D.source D.chartMap D.chartComm
  let δI : RingedToposMorphism.Iso ((R dA).comp (R pI)) ((R qI).comp (R dB)) :=
    (I.totalSquares hX hU hS hS).1.choose_spec.choose
  let δJ : RingedToposMorphism.Iso ((R dC).comp (R pJ)) ((R qJ).comp (R dD)) :=
    (J.totalSquares hY hV hT hT).1.choose_spec.choose
  let δG : RingedToposMorphism.Iso ((R dA).comp (R pG)) ((R qG).comp (R dC)) :=
    (G.totalSquares hX hY hS hT).1.choose_spec.choose
  let δH : RingedToposMorphism.Iso ((R dB).comp (R pH)) ((R qH).comp (R dD)) :=
    (H.totalSquares hU hV hS hT).1.choose_spec.choose
  let εA := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) A.source hX
  let εB := relativeCotangentAugmentation hU.isAlgebraicStack (𝟙 U.toSchPseudofunctor) (stackIdentity_isRepresentable U) B.source hU
  let εC := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor) (stackIdentity_isRepresentable Y) C.source hY
  let εD := relativeCotangentAugmentation hV.isAlgebraicStack (𝟙 V.toSchPseudofunctor) (stackIdentity_isRepresentable V) D.source hV
  let sq := (K.totalSquares hU hV hX.isAlgebraicStack hY.isAlgebraicStack).1.choose_spec.choose
  have right := paste.1
  have left := paste.2
  have right' : RingedToposChartCellPastes (F := ηI) (Fm := ηJ) (F' := R pJ)
      (p₁ := ηH) (p₂ := εD) (q₁ := ηG) (q₂ := εC) cube top (ringedToposIsoSymm cJ)
      ((ringedToposIsoSymm cH).trans cH) ((ringedToposIsoSymm cG).trans cG) := by
    rw [ringedIsoSymm_trans,ringedIsoSymm_trans]
    exact right
  let adj := (derivedPullbackDirectImageAdjunction.{1} _ _ εD).derivedAdj
  have hn := relativeDmCotangentDescent_counit_isIso D hV hT
  have hz := relativeDmCotangentDescent_counit_isIso PJ hV hY.isAlgebraicStack
  have full := coneSpecialization_counitFull adj
    (Y := ringedToposCotangentComplex.{1} (R dD))
    (Z := ringedToposCotangentComplex.{1} (R pJ)) z' hn hz
  let := (modulePullback_preserves_kflat_and_quasi_iso.{1} _ _ (R pH)).choose
  let ι' := asIso (ringedToposPullbackCochainComparison.{1} _ _ (R pH))
  have gD := (relativeDmCotangent_pasting hX hY hY hS hT hT g k (𝟙 _) (𝟙 _)
    eg ((λ_ y) ≪≫ (ρ_ y).symm) A C C).2.2 G
  have hD := (relativeDmCotangent_pasting hU hV hV hS hT hT h k (𝟙 _) (𝟙 _)
    eh ((λ_ v) ≪≫ (ρ_ v).symm) B D D).2.2 H
  have kD := (relativeDmCotangent_pasting hU hV hV hX.isAlgebraicStack hY.isAlgebraicStack hY.isAlgebraicStack
    h g (𝟙 _) (𝟙 _) rx ((λ_ j) ≪≫ (ρ_ j).symm) PI PJ PJ).2.2 K
  rw [gD,hD,kD,G.cotangentMap_def,H.cotangentMap_def,K.cotangentMap_def]
  exact CotangentConeModel.compare cH cG left right' (R dA) (R dC) (R qG) δG (R dB) (R dD)
    (R qI) (R qJ) (R qH) δI δJ δH he.symm l l' x z x' z' π π' mi mj ι ι' hι rfl
    full.1 hz full.2.1 full.2.2
end HodgeAtoms.Stack
