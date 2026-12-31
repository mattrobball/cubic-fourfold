module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dm_stack_dual_picard_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_dual_picard_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_dual_picard_algebraic_total
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.homogeneous_cone_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_cone_translation_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_quotient_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.noetherian_cover
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.chart_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_restricted_dual_arrow_linear

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.realized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.derived_picard_scalar_action_comparison.api
public import TauCeti.CategoryTheory.Sites.Descent.Over

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.big_flat_quotient_total_equivalence_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.atlas_iso

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.section_model

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_mark

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.yoneda_action

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_target

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans DirectSum

open CategoryTheory.Limits

namespace HodgeAtoms

open HodgeAtoms.Cones
set_option quotPrecheck false
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "onTest(" φ ", " T ")" => (((φ).hom.as.app ⟨op T⟩).toNatTrans.app)
local notation "res(" Z ", " f ")" => ((Z).toSchPseudofunctor.map (f).op.toLoc).toFunctor
local notation "resNat(" φ ", " f ")" => (((φ).naturality (f).op.toLoc).hom.toNatTrans.app)


set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

set_option cleanup.letToHave false in
/-- Compare zero and scalar multiplication for a fixed map representing the marked universal section. -/
theorem chartNativeScalarComparisons
    {Base : Scheme.{0}}
    [IsLocallyNoetherian Base]
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    (P : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    {Ecal : StackInGroupoids.{0}}
    (π : Ecal.toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X Ecal π
      (StackOver.ofSlice F hF hStk).toBase)
    (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) P)
    {W : Scheme.{0}} [IsLocallyNoetherian W]
    (u : (schemeStack W).toSchPseudofunctor ⟶
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (sU : W ⟶ Base)
    (hsU : u ≫ (StackOver.ofSlice F hF hStk).toBase ≅ schemeStackMap sU)
    (cW : W ⟶ Base) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (hyW : Nonempty ((u.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ ≅
      (inclFibre (F := F) W cW).obj yW))
    (G₀ G₁ : QuasicoherentSheaf W)
    (hG₀ : Scheme.Modules.isFiniteLocallyFree W G₀.obj)
    (hG₁ : Scheme.Modules.isFiniteLocallyFree W G₁.obj)
    (δ : G₀ ⟶ G₁) :
    let O := FlatRing(site)
    let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
    let forgetBig := Pseudofunctor.CoGrothendieck.forget Fbig
    let Jbig := forgetBig.inducedTopology (Scheme.fppfTopology.over Base)
    let Rbase := (commRingSheafUniverseLift.{1, 0, 0, 1}
      (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj
    ∀ (eSite : Fbig.CoGrothendieck ≌ AsSmall.{1} F.CoGrothendieck)
      (hR : Presheaf.IsSheaf Jbig (forgetBig.op ⋙ Rbase))
      (rSite : forgetBig.op ⋙ Rbase ≅ eSite.functor.op ⋙ O.obj)
      (hSite : eSite.functor.inducedTopology (FlatTopology(F, site)) = Jbig),
      eSite.functor ⋙ AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F = forgetBig →
      let Pic := eSite.functor.op.toPseudofunctor.comp P
      let linearPicard :=
        (linearPicard_siteEquivalence eSite hSite ⟨_, hR⟩ O rSite P linearFlat).choose
      let projection := totalStackProj Pic
      ∀ nativeModel : Ecal.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck,
        ∀ ca : IntrinsicConeActionComparisonMaps action linearPicard
          (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ eSite.inverse) nativeModel,
        intrinsicConeScalarUnitZeroComparison ca → intrinsicConeScalarMulComparison ca →
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let Y : AsSmall.{1} F.CoGrothendieck := AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)
    let O := (FlatRing(site)).over Y
    let J := (FlatTopology(F, site)).over Y
    let m := (flatSlice_vectorModuleRealizationBundle F site Y).functor.map δ
    let T := SheafOfModules.toSheaf.{1} (ringCatSheaf O)
    let L := (@moduleQuotient_linearPicard _ _ _ O _
        (fun _ => inferInstance)
        (fun V => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
          (J.over V)) _ _ m).choose
    let A := chartPicardRestrictedLinear Y P linearFlat
    ∀ H : PicardStackMorphism
          (abelianQuotientStack J (T.obj _) (T.obj _) (T.map m)) (P.over Y)
          (fun c => L.monoidal c.as.unop) (fun c => A.monoidal c.as.unop)
          (fun c => L.symmetric c.as.unop) (fun c => A.symmetric c.as.unop)
          (fun f => L.restrictionMonoidal f) (fun f => A.restrictionMonoidal f),
    Nonempty (PicardStackScalarCompatibility L A H) →
    let θ := chartPointFunctor F cW yW
    ∀ ν : θ ⋙ skelP F Y ≅ 𝟭 _,
    let r := flatSlice_vectorModuleRealizationBundle F site Y
    let b₁ := CategoryTheory.Functor.isoWhiskerRight (NatIso.op ν)
      ((csaSec W G₁).obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ≪≫
      CategoryTheory.Functor.isoWhiskerLeft θ.op (r.comparison.app G₁).symm
    let F₁ : FiniteLocallyFreeSheaf W := ⟨G₁.obj, hG₁⟩
    let hD := dualFiniteLocallyFreeSheaf_isCoherent F₁
    let D := (FiniteLocallyFreeSheaf.toQuasicoherent W).obj F₁.dual
    let B := dualPicardChartSymmetricConeAlgebra D hD
    let C := gradedConeScheme B
    let t := Over.mk (gradedConeProj B)
    let Q := θ.op.toPseudofunctor.comp (P.over Y)
    let p := Pseudofunctor.CoGrothendieck.forget Q ⋙ Over.forget W
    let Z := TauCeti.Stack.twoFiberProduct.{1, 0} π u
    ∀ (s : ((csaSec W G₁).over t).obj.obj (op (Over.mk (𝟙 t)))),
      (totalSpaceSectionPoint F₁ t s).left = (dualPicardChartConeSchemeIsoTotalSpace F₁ hD).hom →
      let y := trivialQuotientObject J (T.obj _) (T.obj _) (T.map m) (θ.obj t)
        (b₁.hom.app (op t) (ULift.up s))
      let z : Q.CoGrothendieck := ⟨t, (H.toStrongTrans.app ⟨op (θ.obj t)⟩).toFunctor.obj y⟩
      let j := sliceExtensionTotalComparison F ⋙ AsSmall.up.{0, 1, 1}
      let G := Over.forget Y
      let a := (nativeModel.functor ⋙ totalStackComparison Pic) ⋙
        coGrothendieckPrecomp eSite.functor P
      let u₁ := chartNativeProjectionComparison eSite P (Pseudofunctor.CoGrothendieck.map π)
        j nativeModel.functor ca.projection
      let w : (schemeStack W).toSchPseudofunctor.CoGrothendieck := ⟨W, ⟨⟨𝟙 W⟩⟩⟩
      ∀ hz : IsTerminal w,
      let d := (Over.equivalenceOfIsTerminal hz).inverse ⋙
        Over.post (X := w) (Pseudofunctor.CoGrothendieck.forget (schemeStack W).toSchPseudofunctor)
      ∀ (u₂ : Pseudofunctor.CoGrothendieck.map u ⋙ j ≅ d ⋙ (θ ⋙ G))
        (r₀ : Ecal.toSchPseudofunctor.obj ⟨op C⟩)
        (ξ : (π.app ⟨op C⟩).toFunctor.obj r₀ ≅
          (u.app ⟨op C⟩).toFunctor.obj ⟨⟨gradedConeProj B⟩⟩),
      (∀ l : t ≅ d.obj ⟨C, ⟨⟨gradedConeProj B⟩⟩⟩, l.hom.left = 𝟙 C →
        ∃ k : (⟨G.obj (θ.obj t), z.fiber⟩ : P.CoGrothendieck) ≅ a.obj ⟨C, r₀⟩,
          k.hom.base ≫ u₁.inv.app ⟨C, r₀⟩ ≫
            j.map ((Pseudofunctor.CoGrothendieck.ι
              (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor C).map ξ.hom) ≫
            u₂.hom.app ⟨C, ⟨⟨gradedConeProj B⟩⟩⟩ = G.map (θ.map l.hom)) →
      let src := (dualPicardChartSymmetricCone D hD).representedStackAction sU
      let proj : (schemeStack C).toSchPseudofunctor ⟶ (schemeStack W).toSchPseudofunctor :=
        schemeStackMap (gradedConeProj B)
      ∀ (q : (schemeStack C).toSchPseudofunctor ⟶ Ecal.toSchPseudofunctor)
        (qOver : q ≫ π ≅ proj ≫ u),
        let b := TauCeti.Stack.twoFiberProduct.lift.{1, 0} π u q proj qOver
        ((⟨r₀, ⟨⟨gradedConeProj B⟩⟩, ξ⟩ : Z.obj ⟨op C⟩) ≅
          (b.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩) →
      ∃ (zeroMod : src.zeroSection ≫ q ≅ u ≫ action.zeroSection)
        (actMod : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)), src.m T s ⋙ atTest(q, T) ≅ atTest(q, T) ⋙ action.m T s),
        (∀ (T : Scheme.{0}) (w : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
          atTest(q, T).map ((src.unitIso T).hom.app w) ≫ (actMod T 1).hom.app w =
            (action.unitIso T).hom.app (atTest(q, T).obj w)) ∧
        (∀ (T : Scheme.{0}) (w : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
          atTest(q, T).map ((src.zeroIso T).hom.app w) ≫ onTest(zeroMod, T) (atTest(proj, T).obj w) =
            (actMod T 0).hom.app w ≫ (action.zeroIso T).hom.app (atTest(q, T).obj w) ≫
              atTest(action.zeroSection, T).map (onTest(qOver, T) w)) ∧
        (∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (w : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
          (actMod T (s * t)).hom.app w ≫ (action.assocIso T s t).hom.app (atTest(q, T).obj w) =
            atTest(q, T).map ((src.assocIso T s t).hom.app w) ≫
              (actMod T s).hom.app ((src.m T t).obj w) ≫ (action.m T s).map ((actMod T t).hom.app w)) ∧
        (∀ {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤))
            (w : (schemeStack C).toSchPseudofunctor.obj ⟨op T⟩),
          atTest(q, T').map (scalarActionPullbackAt proj (schemeStackMap sU) src.action f s (src.restrictSection f s) w) ≫
              resNat(q, f) ((src.m T s).obj w) ≫ res(Ecal, f).map ((actMod T s).hom.app w) =
            (actMod T' (f.appTop s)).hom.app (res((schemeStack C), f).obj w) ≫
              (action.m T' (f.appTop s)).map (resNat(q, f) w) ≫
                scalarActionPullbackAt π (StackOver.ofSlice F hF hStk).toBase action.action f s (action.restrictSection f s) (atTest(q, T).obj w)) := by
  intro O Fbig forgetBig Jbig Rbase eSite hR rSite hSite hOver Pic linearPicard projection
    nativeModel ca hunit hm Y OY J m T L A H hH θ ν r b₁ F₁ hD D B C t Q p Z s hs
    y z j G a u₁ w hz d u₂ r₀ ξ hk src proj q qOver b hq
  let E := j ⋙ eSite.inverse
  have laws := chartNativeTargetLaws action linearPicard E nativeModel ca hunit hm
  let coeff := fun (v : Ecal.toSchPseudofunctor.CoGrothendieck) (r : Γ(v.base, ⊤)) =>
    let e := intrinsicConeActionCompareAt ca v.base r v.fiber
    Rbase.map ((totalStackComparison Pic).map e.projection.hom).base.base.op e.point.fiber.fst.1.as
  let cmp := fun (v : Ecal.toSchPseudofunctor.CoGrothendieck) (r : Γ(v.base, ⊤)) =>
    (chartNativeScaleData linearPicard (intrinsicConeActionCompareAt ca v.base r v.fiber)).choose
  exact chartNativeShared action src q u qOver linearPicard E nativeModel ca coeff cmp
    laws.1 laws.2
    (chartNativeScalarSource F hF hStk site P π action linearFlat u hu sU hsU cW yW hyW
      G₀ G₁ hG₀ hG₁ δ eSite hR rSite hSite hOver nativeModel ca H hH ν s hs hz u₂ r₀ ξ hk q qOver hq)

set_option cleanup.letToHave false in
/-- Identify the chart restriction of the native Picard stack with the
geometric pullback, carrying the image of the specified section to the lift
of a morphism of pointed actions. -/
theorem chartNativeScalarPoint
    {Base : Scheme.{0}}
    [IsLocallyNoetherian Base]
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    (P : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    {Ecal : StackInGroupoids.{0}}
    (π : Ecal.toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X Ecal π
      (StackOver.ofSlice F hF hStk).toBase)
    (linearFlat : StructureSheafLinearPicardStack FlatTopology(F, site) FlatRing(site) P)
    (hnative :
    let O := FlatRing(site)
    let Fbig := (F.comp (catULift.{1})).comp (catObjectULift.{2})
    let forgetBig := Pseudofunctor.CoGrothendieck.forget Fbig
    let Jbig := forgetBig.inducedTopology (Scheme.fppfTopology.over Base)
    let Rbase := (commRingSheafUniverseLift.{1, 0, 0, 1}
      (AlgebraicGeometry.Scheme.bigStructureSheaf Base)).obj
    ∃ (eSite : Fbig.CoGrothendieck ≌ AsSmall.{1} F.CoGrothendieck)
      (hR : Presheaf.IsSheaf Jbig (forgetBig.op ⋙ Rbase))
      (rSite : forgetBig.op ⋙ Rbase ≅ eSite.functor.op ⋙ O.obj)
      (hSite : eSite.functor.inducedTopology (FlatTopology(F, site)) = Jbig),
      eSite.functor ⋙ AsSmall.down ⋙ Pseudofunctor.CoGrothendieck.forget F = forgetBig ∧
      let Pic := eSite.functor.op.toPseudofunctor.comp P
      let linearPicard :=
        (linearPicard_siteEquivalence eSite hSite ⟨_, hR⟩ O rSite P linearFlat).choose
      let projection := totalStackProj Pic
      ∃ nativeModel : Ecal.toSchPseudofunctor.CoGrothendieck ≌ (totalStack Pic).CoGrothendieck,
        Nonempty (nativeModel.functor ⋙ Pseudofunctor.CoGrothendieck.map projection ≅
          Pseudofunctor.CoGrothendieck.map π ⋙ sliceExtensionTotalComparison F ⋙
            AsSmall.up ⋙ eSite.inverse) ∧
        comparesIntrinsicConeScalarAction action linearPicard
          (sliceExtensionTotalComparison F ⋙ AsSmall.up ⋙ eSite.inverse) nativeModel)
    {W : Scheme.{0}} [IsLocallyNoetherian W]
    (u : (schemeStack W).toSchPseudofunctor ⟶
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (sU : W ⟶ Base)
    (hsU : u ≫ (StackOver.ofSlice F hF hStk).toBase ≅ schemeStackMap sU)
    (cW : W ⟶ Base) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (hyW : Nonempty ((u.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ ≅
      (inclFibre (F := F) W cW).obj yW))
    (G₀ G₁ : QuasicoherentSheaf W)
    (hG₀ : Scheme.Modules.isFiniteLocallyFree W G₀.obj)
    (hG₁ : Scheme.Modules.isFiniteLocallyFree W G₁.obj)
    (δ : G₀ ⟶ G₁) :
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let Y : AsSmall.{1} F.CoGrothendieck := AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)
    let O := (FlatRing(site)).over Y
    let J := (FlatTopology(F, site)).over Y
    let m := (flatSlice_vectorModuleRealizationBundle F site Y).functor.map δ
    let T := SheafOfModules.toSheaf.{1} (ringCatSheaf O)
    let L := (@moduleQuotient_linearPicard _ _ _ O _
        (fun _ => inferInstance)
        (fun V => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _
          (J.over V)) _ _ m).choose
    let A := chartPicardRestrictedLinear Y P linearFlat
    ∀ H : PicardStackMorphism
          (abelianQuotientStack J (T.obj _) (T.obj _) (T.map m)) (P.over Y)
          (fun c => L.monoidal c.as.unop) (fun c => A.monoidal c.as.unop)
          (fun c => L.symmetric c.as.unop) (fun c => A.symmetric c.as.unop)
          (fun f => L.restrictionMonoidal f) (fun f => A.restrictionMonoidal f),
    Nonempty (PicardStackScalarCompatibility L A H) →
    let θ := chartPointFunctor F cW yW
    ∀ ν : θ ⋙ skelP F Y ≅ 𝟭 _,
    let r := flatSlice_vectorModuleRealizationBundle F site Y
    let b₁ := CategoryTheory.Functor.isoWhiskerRight (NatIso.op ν)
      ((csaSec W G₁).obj ⋙ AddCommGrpCat.uliftFunctor.{1, 0}) ≪≫
      CategoryTheory.Functor.isoWhiskerLeft θ.op (r.comparison.app G₁).symm
    let F₁ : FiniteLocallyFreeSheaf W := ⟨G₁.obj, hG₁⟩
    let hD := dualFiniteLocallyFreeSheaf_isCoherent F₁
    let D := (FiniteLocallyFreeSheaf.toQuasicoherent W).obj F₁.dual
    let B := dualPicardChartSymmetricConeAlgebra D hD
    let C := gradedConeScheme B
    let t := Over.mk (gradedConeProj B)
    let Q := θ.op.toPseudofunctor.comp (P.over Y)
    let p := Pseudofunctor.CoGrothendieck.forget Q ⋙ Over.forget W
    let Z := TauCeti.Stack.twoFiberProduct.{1, 0} π u
    ∀ (s : ((csaSec W G₁).over t).obj.obj (op (Over.mk (𝟙 t)))),
      (totalSpaceSectionPoint F₁ t s).left = (dualPicardChartConeSchemeIsoTotalSpace F₁ hD).hom →
      let y := trivialQuotientObject J (T.obj _) (T.obj _) (T.map m) (θ.obj t)
        (b₁.hom.app (op t) (ULift.up s))
      let z : Q.CoGrothendieck := ⟨t, (H.toStrongTrans.app ⟨op (θ.obj t)⟩).toFunctor.obj y⟩
      ∃ (g : Q.CoGrothendieck ≌ Z.CoGrothendieck)
        (v : g.functor ⋙ Pseudofunctor.CoGrothendieck.forget Z ≅ p)
        (R : Cones.ActionMorphismOver action u
          ((dualPicardChartSymmetricCone D hD).representedStackAction sU)),
        let b := TauCeti.Stack.twoFiberProduct.lift.{1, 0} π u R.q
          (schemeStackMap (gradedConeProj B)) R.over
        ∃ j : g.functor.obj z ≅ ⟨C, (b.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩⟩,
          j.hom.base = v.hom.app z := by
  intro Y O J m T L A H hH θ ν r b₁ F₁ hD D B C t Q p Z s hs y z
  obtain ⟨e, hR, rSite, hSite, he, model, _, hcomp⟩ := id hnative
  obtain ⟨ca, hzero, hmul⟩ := id hcomp
  obtain ⟨hz, u₂, lift⟩ := chartNativeMarkedRepresentative F hF hStk P π u cW yW hyW
    e model ca.projection
  obtain ⟨r₀, ξ, mark, g, v, i, hi⟩ := lift z
  let src := (dualPicardChartSymmetricCone D hD).representedStackAction sU
  have hc := chartNativeScalarComparisons F hF hStk site P π action linearFlat u hu
    sU hsU cW yW hyW G₀ G₁ hG₀ hG₁ δ e hR rSite hSite he model ca hzero hmul
    H hH ν s hs hz u₂ r₀ ξ mark
  obtain ⟨R, ⟨k⟩⟩ := chartActionLiftOfYoneda action u (gradedConeProj B) src r₀ ξ (by
    intro q o b k
    obtain ⟨zeroMod, actMod, h₁, h₀, h₂, hn⟩ := hc q o k
    exact actionMorphismOverOfComparisons action u src q o zeroMod actMod h₁ h₀ h₂ hn)
  refine ⟨g, v, R, i ≪≫ (Pseudofunctor.CoGrothendieck.ι Z C).mapIso k, ?_⟩
  exact (Category.comp_id i.hom.base).trans hi

end HodgeAtoms
