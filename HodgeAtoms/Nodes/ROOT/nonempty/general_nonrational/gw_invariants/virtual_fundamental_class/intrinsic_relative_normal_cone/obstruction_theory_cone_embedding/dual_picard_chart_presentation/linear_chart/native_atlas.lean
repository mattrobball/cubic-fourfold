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

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_post

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans DirectSum

open CategoryTheory.Limits

namespace HodgeAtoms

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
/-- The total category of the quotient of sections is identified over schemes
with the pulled-back stack. The universal trivial object corresponds to
the lift of a morphism of pointed actions to the original stack. -/
theorem linearSlice_nativeAtlas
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
    (δ : G₀ ⟶ G₁)
    (hlinear :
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
      ∃ H : PicardStackMorphism
          (abelianQuotientStack J (T.obj _) (T.obj _) (T.map m)) (P.over Y)
          (fun c => L.monoidal c.as.unop) (fun c => A.monoidal c.as.unop)
          (fun c => L.symmetric c.as.unop) (fun c => A.symmetric c.as.unop)
          (fun f => L.restrictionMonoidal f) (fun f => A.restrictionMonoidal f),
        (∀ V : Over Y, (H.toStrongTrans.app ⟨op V⟩).toFunctor.IsEquivalence) ∧
        Nonempty (PicardStackScalarCompatibility L A H)) :
    let F₀ : FiniteLocallyFreeSheaf W := ⟨G₀.obj, hG₀⟩
    let F₁ : FiniteLocallyFreeSheaf W := ⟨G₁.obj, hG₁⟩
    let d : F₀ ⟶ F₁ := ObjectProperty.homMk δ.hom
    let hD := dualFiniteLocallyFreeSheaf_isCoherent F₁
    let D := (FiniteLocallyFreeSheaf.toQuasicoherent W).obj F₁.dual
    let B := dualPicardChartSymmetricConeAlgebra D hD
    let C := gradedConeScheme B
    let T := Over.mk (gradedConeProj B)
    let J := Scheme.fppfTopology.over W
    let A₀ : Sheaf J AddCommGrpCat.{0} := ⟨F₀.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf F₀⟩
    let A₁ : Sheaf J AddCommGrpCat.{0} := ⟨F₁.obj.bigPresheaf.presheaf, isSheaf_bigPresheaf_fppf F₁⟩
    let m : A₀ ⟶ A₁ := ObjectProperty.homMk
      ((PresheafOfModules.toPresheaf (Scheme.bigRingCatSheaf W).obj).map
        ((Scheme.bigPresheafFunctor W).map d.hom))
    let Q := abelianQuotientStack J A₀ A₁ m
    let p := Pseudofunctor.CoGrothendieck.forget Q ⋙ Over.forget W
    let Z := TauCeti.Stack.twoFiberProduct.{1, 0} π u
    ∀ (s : (A₁.over T).obj.obj (op (Over.mk (𝟙 T)))),
      (totalSpaceSectionPoint F₁ T s).left = (dualPicardChartConeSchemeIsoTotalSpace F₁ hD).hom →
      let z : Q.CoGrothendieck := ⟨T, trivialQuotientObject J A₀ A₁ m T s⟩
      ∃ (g : Q.CoGrothendieck ≌ Z.CoGrothendieck)
        (v : g.functor ⋙ Pseudofunctor.CoGrothendieck.forget Z ≅ p)
        (R : Cones.ActionMorphismOver action u
          ((dualPicardChartSymmetricCone D hD).representedStackAction sU)),
        let b := TauCeti.Stack.twoFiberProduct.lift.{1, 0} π u R.q
          (schemeStackMap (gradedConeProj B)) R.over
        ∃ j : g.functor.obj z ≅ ⟨C, (b.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩⟩,
          j.hom.base = v.hom.app z := by
  intro F₀ F₁ d hD D B C t J A₀ A₁ m Q p Z s hs z
  letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  obtain ⟨ν, g, v, i, hi⟩ := chartSectionMarkedModel F site cW yW G₀ G₁ δ t s
  obtain ⟨H, he, hc⟩ := hlinear
  obtain ⟨k, w, R, j, hj⟩ := chartNativeScalarPoint F hF hStk site P π action linearFlat
    hnative u hu sU hsU cW yW hyW G₀ G₁ hG₀ hG₁ δ H hc ν s hs
  let b' := TauCeti.Stack.twoFiberProduct.lift.{1, 0} π u R.q
    (schemeStackMap (gradedConeProj B)) R.over
  obtain ⟨l, u', r, hr⟩ := chartMarkedPostcompose (chartPointFunctor F cW yW) (Over.forget W)
    Q Z H.toStrongTrans he t (trivialQuotientObject J A₀ A₁ m t s) _
    ((b'.app ⟨op C⟩).toFunctor.obj ⟨⟨𝟙 C⟩⟩) g v i hi k w j hj
  exact ⟨l, u', R, r, hr⟩

end HodgeAtoms
