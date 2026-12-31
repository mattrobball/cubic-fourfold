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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.linear_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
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
/-- A realized two-term complex on the flat slice gives a pointed atlas. -/
theorem exists_pointedTranslationChart
    {Base : Scheme.{0}}
    [IsLocallyNoetherian Base]
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))) ℤ)
    (P : Pseudofunctor (LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ) Cat.{1, 2})
    (zeroP : PicardZeroData P)
    {Ecal : StackInGroupoids.{0}}
    (π : Ecal.toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X Ecal π
      (StackOver.ofSlice F hF hStk).toBase)
    (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌ P.CoGrothendieck)
    (hScalar : ComparesDerivedPicardScalarAction F hF hStk site
      ((goodTruncationArrow _).obj Krep) (V := Ecal) (π := π) action P zeroP model)
    {W : Scheme.{0}} [IsLocallyNoetherian W]
    (u : (schemeStack W).toSchPseudofunctor ⟶
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (sU : W ⟶ Base)
    (hsU : u ≫ (StackOver.ofSlice F hF hStk).toBase ≅ schemeStackMap sU)
    (cW : W ⟶ Base) (yW : F.obj ⟨op (Over.mk cW)⟩)
    (hyW : Nonempty ((u.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ ≅
      (inclFibre (F := F) W cW).obj yW))
    [HasDerivedCategory.{1} (SheafOfModules.{1}
      ((ringCatSheaf (FlatRing(site))).over
        (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))))]
    (G₀ G₁ : QuasicoherentSheaf W)
    (hG₀ : Scheme.Modules.isFiniteLocallyFree W G₀.obj)
    (hG₁ : Scheme.Modules.isFiniteLocallyFree W G₁.obj)
    (δ : G₀ ⟶ G₁)
    (hδ : Nonempty ((DerivedCategory.Q.obj
          (((SheafOfModules.overFunctor.{1} (ringCatSheaf (FlatRing(site)))
              (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).mapHomologicalComplex
            (ComplexShape.up ℤ)).obj Krep)) ≅
          DerivedCategory.Q.obj
          (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1)
            ((flatSlice_vectorModuleRealizationBundle F site
              (AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))).functor.map δ)
            (by decide)))) :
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
  obtain ⟨L, hc⟩ := (comparesDerivedPicardScalarAction_iff F hF hStk site _
    (π := π) action P zeroP model).mp hScalar
  obtain ⟨e, hR, r, hsite, he, _, hl, n, _, hn, ha⟩ :=
    (comparesDerivedPicardScalarActionWith_iff F hF hStk site _
      (π := π) action P zeroP model L).mp hc
  refine exists_pointedChartOfLinearSlice F hF hStk site P π action L
    ⟨e, hR, r, hsite, he, n, hn, ha⟩ u hu sU hsU cW yW hyW G₀ G₁ hG₀ hG₁ δ ?_
  obtain ⟨g, hg, kg, _⟩ := hl
  let Y : AsSmall.{1} F.CoGrothendieck := AsSmall.up.obj (⟨Over.mk cW, yW⟩ : F.CoGrothendieck)
  let m := (flatSlice_vectorModuleRealizationBundle F site Y).functor.map δ
  let J := FlatTopology(F, site)
  have hJU : ∀ U, (J.over U).WEqualsLocallyBijective (Type 1) :=
    fun U => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _ (J.over U)
  have hJV : ∀ V, ((J.over Y).over V).WEqualsLocallyBijective (Type 1) :=
    fun V => @GrothendieckTopology.instWEqualsLocallyBijectiveTypeFun.{1, 1} _ _ ((J.over Y).over V)
  obtain ⟨hs, hb⟩ := abelianSheafification_of_slices.{1, 1, 1} (J.over Y)
  obtain ⟨hlim, hcol⟩ := (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site))) Y).1
  have hadd : (SheafOfModules.overFunctor.{1} (ringCatSheaf (FlatRing(site))) Y).Additive :=
    { map_add := by intros; rfl }
  exact chartSliceTruncationScalarEquivalence (FlatRing(site)) Y Krep m hδ.some L g hg kg

end HodgeAtoms
