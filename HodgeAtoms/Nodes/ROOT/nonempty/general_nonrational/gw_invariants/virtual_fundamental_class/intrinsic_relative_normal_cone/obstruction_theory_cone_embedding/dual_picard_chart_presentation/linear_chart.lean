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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.coproduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.pointed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.atlas.transport.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_locally_small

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

/-- Recover atlas properties and the base projection from equivariance. -/
theorem dualPicardChartAtlas_transport
    {Base W : Scheme.{0}} [IsLocallyNoetherian W]
    {X Ecal : StackInGroupoids.{0}}
    {q : X.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
    (π : Ecal.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (action : Cones.PointedContractingA1Action X Ecal π q)
    (u : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (sU : W ⟶ Base) (hsU : u ≫ q ≅ schemeStackMap sU)
    (F₀ F₁ : FiniteLocallyFreeSheaf W) (d : F₀ ⟶ F₁)
    (Φ : (vectorBundleTranslationQuotient d).X.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} π u) :
      let hD := dualFiniteLocallyFreeSheaf_isCoherent F₁
      let D := (FiniteLocallyFreeSheaf.toQuasicoherent W).obj F₁.dual
      let B := dualPicardChartSymmetricConeAlgebra D hD
      let a := dualPicardChartAtlas d hD ≫ Φ
      (∀ T : Scheme.{0}, (Φ.app (.mk (op T))).toFunctor.IsEquivalence) →
      (∃ atlas : Cones.EquivariantMorphism
        ((dualPicardChartSymmetricCone D hD).representedStackAction sU)
        (action.pullback u (schemeStackMap sU) hsU),
        atlas.φ = schemeStackMap (𝟙 (gradedConeScheme B)) ≫ a) →
      IsRepresentableWith (HoldsViaSome @Smooth) a ∧
      IsRepresentableWith (HoldsViaSome @Surjective) a ∧
      Nonempty (a ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} π u ≅
        Pseudofunctor.ofPresheafMap (yoneda.map (gradedConeProj B))) ∧
      ∃ atlas : Cones.EquivariantMorphism
        ((dualPicardChartSymmetricCone D hD).representedStackAction sU)
        (action.pullback u (schemeStackMap sU) hsU),
        atlas.φ = schemeStackMap (𝟙 (gradedConeScheme B)) ≫ a := by
  dsimp only
  rintro hΦ ⟨atlas, ha⟩
  let hD := dualFiniteLocallyFreeSheaf_isCoherent F₁
  let a := dualPicardChartAtlas d hD ≫ Φ
  have hf : ∀ T, (Φ.app T).toFunctor.IsEquivalence := fun T => hΦ T.as.unop
  let e := Φ.equivalenceOfIsEquivalence
  obtain ⟨hs, ht⟩ := dualPicardChartAtlas_isRepresentable d hD
  refine ⟨ (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Smooth) e (dualPicardChartAtlas d hD)).mp hs,
    (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Surjective) e (dualPicardChartAtlas d hD)).mp ht, ?_, atlas, ha⟩
  have h := atlas.overX
  rw [ha, HodgeAtoms.Stack.schemeStackMap_id_eq] at h
  exact ⟨(Bicategory.whiskerRightIso (λ_ a).symm _) ≪≫ h⟩

set_option cleanup.letToHave false in
/-- On a fixed coproduct of two-term charts, realize the linear quotient so its
trivial torsor atlas intertwines the pointed scalar actions. -/
theorem exists_dualPicardLinearChart
    {Base : Scheme.{0}}
    [IsLocallyNoetherian Base]
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site) (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (finiteX : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (StackOver.ofSlice F hF hStk))
    (v : Sheaf.RingedToposMorphism EtaleRing(F, hF, hStk) FlatRing(site))
    (hv : IsCanonicalBigFlatToSmallEtaleRingedTopos F hF hStk site hX v)
    (E : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk)))))
    {Ecal : StackInGroupoids.{0}}
    (π : Ecal.toSchPseudofunctor ⟶ (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (action : Cones.PointedContractingA1Action (StackOver.ofSlice F hF hStk).X Ecal π
      (StackOver.ofSlice F hF hStk).toBase)
    (model : Ecal.toSchPseudofunctor.CoGrothendieck ≌
      (dmStackDualPicard F hF hStk site hX v E).CoGrothendieck)
    (hScalar :
      let Fl := SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))
      let K := (DmStackDualComplex F hF hStk site hX v (HodgeAtoms.derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj (op E)
      let Krep : CochainComplex Fl ℤ := (DerivedCategory.Q (C := Fl)).objPreimage K
      let trunc := (goodTruncationArrow Fl).obj Krep
      ComparesDerivedPicardScalarAction F hF hStk site trunc
        (V := Ecal) (π := π) action (dmStackDualPicard F hF hStk site hX v E)
        (dmStackDualPicardZero F hF hStk site hX v E) model)
    {I : Type} (V : I → Scheme.{0}) [IsLocallyNoetherian (∐ V)]
    (w : ∀ i, (schemeStack (V i)).toSchPseudofunctor ⟶
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (u : (schemeStack (∐ V)).toSchPseudofunctor ⟶
      (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (hi : ∀ i, Nonempty (schemeStackMap (Sigma.ι V i) ≫ u ≅ w i))
    (hw : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (w i))
    (hp : ∀ i, HasLocalPresentation hX E (w i))
    (sU : (∐ V) ⟶ Base)
    (hsU : u ≫ (StackOver.ofSlice F hF hStk).toBase ≅ schemeStackMap sU) :
    ∃ (F₀ F₁ : FiniteLocallyFreeSheaf (∐ V)) (d : F₀ ⟶ F₁)
      (Φ : (vectorBundleTranslationQuotient d).X.toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{1, 0} π u),
      let hD := dualFiniteLocallyFreeSheaf_isCoherent F₁
      let D := (FiniteLocallyFreeSheaf.toQuasicoherent (∐ V)).obj F₁.dual
      let B := dualPicardChartSymmetricConeAlgebra D hD
      let a := dualPicardChartAtlas d hD ≫ Φ
      (∀ T : Scheme.{0}, (Φ.app (.mk (op T))).toFunctor.IsEquivalence) ∧
      IsRepresentableWith (HoldsViaSome @Smooth) a ∧
      IsRepresentableWith (HoldsViaSome @Surjective) a ∧
      Nonempty (a ≫ TauCeti.Stack.twoFiberProduct.snd.{1, 0} π u ≅
        Pseudofunctor.ofPresheafMap (yoneda.map (gradedConeProj B))) ∧
      ∃ atlas : Cones.EquivariantMorphism
        ((dualPicardChartSymmetricCone D hD).representedStackAction sU)
        (action.pullback u (schemeStackMap sU) hsU),
        atlas.φ = schemeStackMap (𝟙 (gradedConeScheme B)) ≫ a := by
  have hpres := hasLocalPresentation_coproduct hX E V w u hu hi hw hp
  let W := ∐ V
  let xW := (u.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩
  obtain ⟨cW, yW, hyW⟩ : ∃ (c : W ⟶ Base) (y : F.obj ⟨op (Over.mk c)⟩),
      Nonempty (xW ≅ (inclFibre (F := F) W c).obj y) :=
    ⟨HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.g xW,
      (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.base_eq xW).symm ▸
        xW.1.fiber,
      ⟨eqToIso
        (HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension.mk_eta xW).symm⟩⟩
  let YW : AsSmall.{1} F.CoGrothendieck :=
    AsSmall.up.obj ⟨Over.mk cW, yW⟩
  let : HasDerivedCategory.{1} (SheafOfModules.{1}
      ((ringCatSheaf (FlatRing(site))).over YW)) := by
    let := derivedSheafLocallySmall ((ringCatSheaf (FlatRing(site))).over YW)
    exact MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  let Fl := SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))
  let K := (DmStackDualComplex F hF hStk site hX v
    (derivedSheafMonoidalClosedData (FlatRing(site)))).obj (op E)
  let Krep := (DerivedCategory.Q (C := Fl)).objPreimage K
  obtain ⟨G₀, G₁, hG₀, hG₁, δ, hδ⟩ :=
    chartRestrictedDualArrow_realized_linear F hF hStk site hX v hv E u hu cW yW hyW
      hpres Krep ⟨(DerivedCategory.Q (C := Fl)).objObjPreimageIso K⟩
  let F₀ : FiniteLocallyFreeSheaf W := ⟨G₀.obj, hG₀⟩
  let F₁ : FiniteLocallyFreeSheaf W := ⟨G₁.obj, hG₁⟩
  let d : F₀ ⟶ F₁ := ObjectProperty.homMk δ.hom
  obtain ⟨Φ, hΦ, atlas, ha⟩ := exists_pointedTranslationChart F hF hStk site Krep
    (dmStackDualPicard F hF hStk site hX v E)
    (dmStackDualPicardZero F hF hStk site hX v E) π action model hScalar u hu sU hsU cW yW hyW G₀ G₁ hG₀ hG₁ δ hδ
  exact ⟨F₀, F₁, d, Φ, hΦ, dualPicardChartAtlas_transport π action u sU hsU
    F₀ F₁ d Φ hΦ ⟨atlas, ha⟩⟩

end HodgeAtoms
