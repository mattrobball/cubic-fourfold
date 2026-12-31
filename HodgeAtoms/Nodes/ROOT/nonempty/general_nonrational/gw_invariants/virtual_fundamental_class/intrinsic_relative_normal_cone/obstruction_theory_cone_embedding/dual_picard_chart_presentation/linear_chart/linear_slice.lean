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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.translation_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.marked_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeEtaleLineBaseChange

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
/-- Geometric chart comparison when a linear equivalence with the quotient
of the given differential on the flat slice has already been chosen. -/
theorem exists_pointedChartOfLinearSlice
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
    ∃ (Φ : (vectorBundleTranslationQuotient d).X.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} π u),
      let hD := dualFiniteLocallyFreeSheaf_isCoherent F₁
      let D := (FiniteLocallyFreeSheaf.toQuasicoherent W).obj F₁.dual
      let B := dualPicardChartSymmetricConeAlgebra D hD
      let a := dualPicardChartAtlas d hD ≫ Φ
      (∀ T : Scheme.{0}, (Φ.app (.mk (op T))).toFunctor.IsEquivalence) ∧
      ∃ atlas : Cones.EquivariantMorphism
        ((dualPicardChartSymmetricCone D hD).representedStackAction sU)
        (action.pullback u (schemeStackMap sU) hsU),
        atlas.φ = schemeStackMap (𝟙 (gradedConeScheme B)) ≫ a := by
  intro F₀ F₁ d
  obtain ⟨s, hs, f, v, i, hi⟩ := translationAtlas_markedEquivalence d
  obtain ⟨g, w, R, j, hj⟩ := linearSlice_nativeAtlas F hF hStk site P π action linearFlat
    hnative u hu sU hsU cW yW hyW G₀ G₁ hG₀ hG₁ δ hlinear s hs
  let hD := dualFiniteLocallyFreeSheaf_isCoherent F₁
  let D := (FiniteLocallyFreeSheaf.toQuasicoherent W).obj F₁.dual
  let B := dualPicardChartSymmetricConeAlgebra D hD
  let a := dualPicardChartAtlas d hD
  let b := TauCeti.Stack.twoFiberProduct.lift.{1, 0} π u R.q
    (schemeStackMap (gradedConeProj B)) R.over
  obtain ⟨Φ, hΦ, ⟨k⟩⟩ := chartStrongEquivalence_of_total_point
    (Q := TauCeti.Stack.twoFiberProduct.{1, 0} π u)
    (fun T => (twoFibreProductStack π u).isGroupoid T.unop) a b _ _ (Iso.refl _)
    f g v w i ((Category.comp_id _).trans hi) j (hj.trans (Category.comp_id _).symm)
  refine ⟨Φ, hΦ, ?_⟩
  rw [schemeStackMap_id_eq]
  exact Cones.exists_equivariantMorphism_of_pullback_iso R hsU _ ((λ_ (a ≫ Φ)) ≪≫ k)

end HodgeAtoms
