module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class.api
import HodgeAtoms.Nodes.Concepts.bf_cone_quotient_chart_on_slice.api
import HodgeAtoms.Nodes.Concepts.bf_cone_realizes_obstruction_arrow.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.chartwise_normal_cone_etale_base.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.smooth_over_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.three_point_virtual_class_smooth_moduli_dimension.fiberwise_equiv_preserves_dimension_at
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
/-- `BfConeRealizesObstructionArrow` does not depend on the structure map `B₀ ⟶ Spec K` of the
base stack `B = ⟨B₀, tb⟩`. -/
private theorem realizesMorphism_changeBaseMap
    {K : Type} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {B₀ : StackInGroupoids.{0}}
    {tb₁ tb₂ : StackInGroupoids.Hom B₀ (schemeStack (Spec (CommRingCat.of K)))}
    (hX : IsDeligneMumford X.X) (hB₀ : IsAlgebraicStack B₀)
    (p₁ : StackOver.Hom X (⟨B₀, tb₁⟩ : StackOver (Spec (CommRingCat.of K))))
    (hw₂ : p₁.left.vcomp tb₂ = X.toBase)
    (E : RelativePerfectObstructionTheory p₁.left hX hB₀)
    {W : StackInGroupoids.{0}} (cone : PresentationCompatibleClosedSubconeStack X W)
    {r₁ : ℕ} {M₁ : StackFiniteLocallyFreeModule X.X}
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX r₁ M₁)
    (q : StackInGroupoids.Hom V₁.total W)
    (hreal : BfConeRealizesObstructionArrow.{0, 0} hX hB₀ p₁ E cone V₁ q) :
    BfConeRealizesObstructionArrow.{0, 0} hX hB₀
      (Over.homMk p₁.left hw₂ :
        StackOver.Hom X (⟨B₀, tb₂⟩ : StackOver (Spec (CommRingCat.of K)))) E cone V₁ q := by
  obtain ⟨F, hF, hStk, site, e, overBase, hM, a, hComp, hSheaf, hLoc, hFl, hAb, A, P, hChart⟩ :=
    (bfConeRealizesObstructionArrow_iff.{0, 0} hX hB₀ p₁ E cone V₁ q).mp hreal
  let φ := (dmStackDerivedPullback e.hom hX hM.1).map E.morphism ≫
    (RelativeDmCotangentDescent hX hM.1 hB₀ hB₀ p₁.left (e.hom ≫ p₁.left) e.hom
      (𝟙 B₀.toSchPseudofunctor)
      (Bicategory.rightUnitor (a := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
        (b := B₀.toSchPseudofunctor) (e.hom ≫ p₁.left)).symm
      E.presentation A).val
  have hEmb := @bfConeQuotientChartOnSlice_toRealizesConeEmbedding.{0, 0}
    (Spec (CommRingCat.of K)) X ⟨B₀, tb₁⟩ F hF hStk site
    hComp hSheaf hLoc hFl hAb hX hB₀ hM
    e.inv overBase (e.hom ≫ p₁.left) a A
    ((dmStackDerivedPullback e.hom hX hM.1).obj (DerivedCategory.Q.obj E.resolution))
    φ P W cone r₁ M₁ V₁ q hChart
  have hChart₂ := @bfConeQuotientChartOnSlice_ofRealizesConeEmbedding.{0, 0}
    (Spec (CommRingCat.of K)) X ⟨B₀, tb₂⟩ F hF hStk site
    hComp hSheaf hLoc hFl hAb hX hB₀ hM
    e.inv overBase (e.hom ≫ p₁.left) a A
    ((dmStackDerivedPullback e.hom hX hM.1).obj (DerivedCategory.Q.obj E.resolution))
    φ P W cone r₁ M₁ V₁ q hEmb
  exact @bfConeRealizesObstructionArrow_of_sliceModel.{0, 0}
    (Spec (CommRingCat.of K)) X ⟨B₀, tb₂⟩ hX hB₀
    (Over.homMk p₁.left hw₂) E W cone r₁ M₁ V₁ q F hF hStk site
    hComp hSheaf hLoc hFl hAb e overBase hM a A P hChart₂

/-- Rebuilding a `BehrendFantechiConeWitness` when the target base stack keeps the same underlying
stack `B₀` and only changes its structure map to `Spec K` (with the same underlying morphism `p`). -/
private def coneWitnessChangeBaseMap
    {K : Type} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {B₀ : StackInGroupoids.{0}}
    {tb₁ tb₂ : StackInGroupoids.Hom B₀ (schemeStack (Spec (CommRingCat.of K)))}
    {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB₁ : SmoothAlgebraicStackOfDimension (⟨B₀, tb₁⟩ : StackOver (Spec (CommRingCat.of K))) b)
    (hB₂ : SmoothAlgebraicStackOfDimension (⟨B₀, tb₂⟩ : StackOver (Spec (CommRingCat.of K))) b)
    (p₁ : StackOver.Hom X (⟨B₀, tb₁⟩ : StackOver (Spec (CommRingCat.of K))))
    (hw₂ : p₁.left.vcomp tb₂ = X.toBase)
    (E : RelativePerfectObstructionTheory p₁.left hX.1 hB₁.1)
    (H : BehrendFantechiConeWitness hX hB₁ p₁ E r₁ r₀) :
    BehrendFantechiConeWitness hX hB₂
      (Over.homMk p₁.left hw₂ :
        StackOver.Hom X (⟨B₀, tb₂⟩ : StackOver (Spec (CommRingCat.of K)))) E r₁ r₀ where
  presentation :=
    { ambient := H.presentation.ambient
      cone := H.presentation.cone
      bundle := H.presentation.bundle
      bundleDM := H.presentation.bundleDM
      quotient := H.presentation.quotient
      projection := H.presentation.projection
      projectionFlat := H.presentation.projectionFlat
      projectionDim := H.presentation.projectionDim
      obstructionRanks := H.presentation.obstructionRanks
      homotopy := H.presentation.homotopy
      coneProjectionAgreement := H.presentation.coneProjectionAgreement
      translationQuotient := H.presentation.translationQuotient
      chartwiseNormalCone := by
        obtain ⟨atlas, normal, normalProjection, toAmbient, toAmbientOver, hCNC⟩ :=
          H.presentation.chartwiseNormalCone
        refine ⟨atlas, normal, normalProjection, toAmbient, toAmbientOver, ?_⟩
        exact (chartwiseNormalCone_iff (B := ⟨B₀, tb₂⟩) hB₂.1 atlas p₁.left H.presentation.ambient
          H.presentation.cone H.presentation.bundle H.presentation.quotient
          H.presentation.projection normal normalProjection toAmbient toAmbientOver).mpr
          ((chartwiseNormalCone_iff (B := ⟨B₀, tb₁⟩) hB₁.1 atlas p₁.left H.presentation.ambient
            H.presentation.cone H.presentation.bundle H.presentation.quotient
            H.presentation.projection normal normalProjection toAmbient toAmbientOver).mp hCNC) }
  M₁ := H.M₁
  M₀ := H.M₀
  δ := H.δ
  V₁ := H.V₁
  V₀ := H.V₀
  bundleEq := H.bundleEq
  projectionEq := H.projectionEq
  dualIso₀ := H.dualIso₀
  dualIso₁ := H.dualIso₁
  dualIsoEq := H.dualIsoEq
  quotientChartMap := H.quotientChartMap
  quotientTrivialization := H.quotientTrivialization
  quotientRestriction := H.quotientRestriction
  quotientChartEquiv := H.quotientChartEquiv
  quotientChartSections := H.quotientChartSections
  quotientHeQ := H.quotientHeQ
  quotientSectionProjection := H.quotientSectionProjection
  quotientTriangle := H.quotientTriangle
  quotientCommutation := H.quotientCommutation
  quotientUniversalSection := H.quotientUniversalSection
  quotientCommutationLaw := H.quotientCommutationLaw
  geometry :=
    { locallyFiniteType := H.geometry.locallyFiniteType
      relativeDM := H.geometry.relativeDM
      charts := H.geometry.charts
      perfect := H.geometry.perfect
      ranks := H.geometry.ranks }
  realizesMorphism :=
    realizesMorphism_changeBaseMap hX.1 hB₁.1 p₁ hw₂ E H.presentation.cone H.V₁
      (H.bundleEq ▸ H.presentation.quotient).left H.realizesMorphism
  conePullbackMap := H.conePullbackMap
  conePullbackSquare := H.conePullbackSquare
  conePullbackApex := H.conePullbackApex
  conePullbackFst := H.conePullbackFst
  conePullbackSnd := H.conePullbackSnd
  coneDimension := H.coneDimension

private theorem behrendFantechiVirtualClass_changeBaseMap
    {K : Type} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {B₀ : StackInGroupoids.{0}}
    {tb₁ tb₂ : StackInGroupoids.Hom B₀ (schemeStack (Spec (CommRingCat.of K)))}
    {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB₁ : SmoothAlgebraicStackOfDimension (⟨B₀, tb₁⟩ : StackOver (Spec (CommRingCat.of K))) b)
    (hB₂ : SmoothAlgebraicStackOfDimension (⟨B₀, tb₂⟩ : StackOver (Spec (CommRingCat.of K))) b)
    (p₁ : StackOver.Hom X (⟨B₀, tb₁⟩ : StackOver (Spec (CommRingCat.of K))))
    (hw₂ : p₁.left.vcomp tb₂ = X.toBase)
    (E : RelativePerfectObstructionTheory p₁.left hX.1 hB₁.1)
    (H : BehrendFantechiConeWitness hX hB₁ p₁ E r₁ r₀) :
    behrendFantechiVirtualClass hX hB₁ p₁ E H =
      behrendFantechiVirtualClass hX hB₂
        (Over.homMk p₁.left hw₂ :
          StackOver.Hom X (⟨B₀, tb₂⟩ : StackOver (Spec (CommRingCat.of K))))
        E (coneWitnessChangeBaseMap hX hB₁ hB₂ p₁ hw₂ E H) :=
  (behrendFantechiVirtualClass_eq hX hB₁ p₁ E H).trans
    (behrendFantechiVirtualClass_eq hX hB₂
      (Over.homMk p₁.left hw₂ :
        StackOver.Hom X (⟨B₀, tb₂⟩ : StackOver (Spec (CommRingCat.of K))))
      E (coneWitnessChangeBaseMap hX hB₁ hB₂ p₁ hw₂ E H)).symm

set_option backward.isDefEq.respectTransparency false in
/-- Helper for `behrendFantechiVirtualClass_reduce_etale_base` with `pL = p'.left.vcomp i`
already substituted so no `eqToHom` transport appears in the compatibility square. -/
private theorem behrendFantechiVirtualClass_reduce_etale_base_aux
    {K : Type} [Field K]
    {X B B' : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b)
    (p' : StackOver.Hom X B')
    (i : StackInGroupoids.Hom B'.X B.X)
    (hi : ∀ V, (i.app V).toFunctor.IsEquivalence)
    (hp_w : (p'.left.vcomp i).vcomp B.toBase = X.toBase)
    (E' : RelativePerfectObstructionTheory (X := X.X) (Y := B'.X) p'.left hX.1 hB'.1)
    (H' : BehrendFantechiConeWitness hX hB' p' E' r₁ r₀)
    (pres : RelativeDmCotangentPresentation (X := X.X) (S := B.X) (p'.left.vcomp i))
    (trans₂ : StackCotangentTransitivityForComposite (X := X.X) (B := B'.X) (S := B.X)
      p'.left i hX.1 hB'.1 hB.1 E'.presentation pres)
    (φ : DerivedCategory.Q.obj E'.resolution ⟶ pres.cotangentObject hX.1 hB.1)
    (hE' : E'.morphism = φ ≫
      relativeDmCotangentChangeBaseMap i _
        trans₂.chartComparison hX.1 hB'.1 hB.1) :
    let p : StackOver.Hom X B := Over.homMk (p'.left.vcomp i) hp_w
    ∃ (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) (p'.left.vcomp i) hX.1 hB.1)
      (H : BehrendFantechiConeWitness hX hB p E r₁ r₀)
      (eRes : DerivedCategory.Q.obj E.resolution ≅ DerivedCategory.Q.obj E'.resolution),
      eRes.hom ≫ φ =
        E.morphism ≫
          (dmCotangentIdentitySquareIso hX.1 hB.1 (p'.left.vcomp i) E.presentation pres).hom ∧
      behrendFantechiVirtualClass hX hB' p' E' H' =
        behrendFantechiVirtualClass hX hB p E H := by
  intro p
  let S := Spec (CommRingCat.of K)
  have hiFib : i.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff i).mpr fun T => hi ⟨Opposite.op T⟩
  have hiEtale : IsRepresentableWith (HoldsViaSome @Etale) i :=
    isRepresentableEtale_of_isFiberwiseEquiv i hiFib
  let eCell : ((𝟙 X.X.toSchPseudofunctor) ≫ (p'.left.vcomp i) :
      X.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅
      (show X.X.toSchPseudofunctor ⟶ B'.X.toSchPseudofunctor from p'.left) ≫
        (show B'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor from i) :=
    Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (p'.left.vcomp i)
  have hDescIso : IsIso (RelativeDmCotangentDescent hX.1 hX.1 hB.1 hB'.1
      (p'.left.vcomp i) p'.left (𝟙 X.X : StackInGroupoids.Hom X.X X.X) i eCell
      pres E'.presentation).val :=
    relativeDmCotangent_etaleBase_isIso hX.1 hB.1 hB'.1 (p'.left.vcomp i) p'.left i
      eCell hiEtale pres E'.presentation
  have hch_eq : relativeDmCotangentChangeBaseMap i _
        trans₂.chartComparison hX.1 hB'.1 hB.1 =
      (dmDerivedPullbackIdentityIso X.X hX.1).inv.app (pres.cotangentObject hX.1 hB.1) ≫
        (RelativeDmCotangentDescent hX.1 hX.1 hB.1 hB'.1
          (p'.left.vcomp i) p'.left (𝟙 X.X.toSchPseudofunctor) i eCell
          pres E'.presentation).val :=
    relativeDmCotangentChangeBaseMap_eq_descent i eCell trans₂.chartComparison hX.1 hB'.1 hB.1
  have hchIso : IsIso (relativeDmCotangentChangeBaseMap i _
      trans₂.chartComparison hX.1 hB'.1 hB.1) := by
    rw [hch_eq]
    have hinv : IsIso ((dmDerivedPullbackIdentityIso X.X hX.1).inv.app
        (pres.cotangentObject hX.1 hB.1)) :=
      inferInstanceAs (IsIso ((dmDerivedPullbackIdentityIso X.X hX.1).app
        (pres.cotangentObject hX.1 hB.1)).inv)
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hinv hDescIso
  have hIsoH0 : IsIso ((DerivedCategory.homologyFunctor _ 0).map φ) := by
    let F := DerivedCategory.homologyFunctor
      (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) 0
    have := hchIso
    let e := asIso (F.map (relativeDmCotangentChangeBaseMap i _
        trans₂.chartComparison hX.1 hB'.1 hB.1))
    have h0 : F.map φ ≫ e.hom = F.map E'.morphism :=
      (F.map_comp φ _).symm.trans (congrArg F.map hE').symm
    have h1 : F.map φ = F.map E'.morphism ≫ e.inv := (Iso.eq_comp_inv e).mpr h0
    rw [h1]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ E'.isoH0 inferInstance
  have hEpiH1 : Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ) := by
    let F := DerivedCategory.homologyFunctor
      (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) (-1)
    have := hchIso
    let e := asIso (F.map (relativeDmCotangentChangeBaseMap i _
        trans₂.chartComparison hX.1 hB'.1 hB.1))
    have h1 : F.map φ ≫ e.hom = F.map E'.morphism :=
      (F.map_comp φ _).symm.trans (congrArg F.map hE').symm
    have heq : F.map φ = F.map E'.morphism ≫ e.inv := (Iso.eq_comp_inv e).mpr h1
    rw [heq]
    exact @epi_comp _ _ _ _ _ _ E'.epiHMinus1 _ inferInstance
  let E : RelativePerfectObstructionTheory (p'.left.vcomp i) hX.1 hB.1 :=
    { presentation := pres
      resolution := E'.resolution
      boundedBelow := E'.boundedBelow
      boundedAbove := E'.boundedAbove
      finiteLocallyFreeMinusOne := E'.finiteLocallyFreeMinusOne
      finiteLocallyFreeZero := E'.finiteLocallyFreeZero
      morphism := φ
      isoH0 := hIsoH0
      epiHMinus1 := hEpiH1 }
  have hRanksE : E.HasRanks r₁ r₀ := H'.geometry.ranks
  obtain ⟨H⟩ := relativeBehrendFantechiConePresentation hX hB p E
    (E.coneHypotheses_of_hasRanks hX hB p hRanksE)
  -- Rebuild `B'` with structure map `i.vcomp B.toBase` so `i` is a `StackOver.Hom`.
  have := hi
  let eqv := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence i
  let B'_alt : StackOver S := ⟨B'.X, i.vcomp B.toBase⟩
  have hinv_over : eqv.inv ≫ B'_alt.toBase ≅ B.toBase :=
    (Bicategory.associator (B := SchPseudofunctor.{0}) eqv.inv i B.toBase).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eqv.counit B.toBase ≪≫
      Bicategory.leftUnitor (B := SchPseudofunctor.{0}) B.toBase
  let invOver : StackOver.Hom B B'_alt :=
    StackOver.Hom.mk' eqv.inv (fun T x =>
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj S)
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hinv_over ⟨Opposite.op T⟩)).hom.app x))
  have hinvFib : invOver.left.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => by
      change (eqv.inv.app ⟨Opposite.op T⟩).toFunctor.IsEquivalence
      rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app]
      exact (Functor.asEquivalence _).symm.isEquivalence_functor
  have hB'_alt : SmoothAlgebraicStackOfDimension B'_alt b :=
    ⟨hB'.1,
      HodgeAtoms.IsSmoothOver.ofFiberwiseEquiv invOver hinvFib hB.2.1,
      hasDimensionAt_of_isFiberwiseEquiv invOver hinvFib hB.2.2⟩
  have hp'_alt_w : p'.left.vcomp B'_alt.toBase = X.toBase :=
    (strongTrans_vcomp_assoc p'.left i B.toBase).symm.trans hp_w
  let p'_alt : StackOver.Hom X B'_alt := Over.homMk p'.left hp'_alt_w
  let iOver : StackOver.Hom B'_alt B := Over.homMk i rfl
  let H'_alt : BehrendFantechiConeWitness hX hB'_alt p'_alt E' r₁ r₀ :=
    coneWitnessChangeBaseMap hX hB' hB'_alt p' hp'_alt_w E' H'
  have hCompat : E.IsBaseChangeCompatible E' (𝟙 X.X) iOver.left eCell := by
    refine ⟨(dmDerivedPullbackIdentityIso X.X hX.1).app (DerivedCategory.Q.obj E'.resolution), ?_⟩
    rw [hE', hch_eq]
    have hnat : (dmDerivedPullbackIdentityIso X.X hX.1).hom.app (DerivedCategory.Q.obj E'.resolution) ≫ φ =
        (dmStackDerivedPullback (𝟙 X.X) hX.1 hX.1).map φ ≫
          (dmDerivedPullbackIdentityIso X.X hX.1).hom.app (pres.cotangentObject hX.1 hB.1) :=
      ((dmDerivedPullbackIdentityIso X.X hX.1).hom.naturality φ).symm
    calc
      (dmDerivedPullbackIdentityIso X.X hX.1).hom.app (DerivedCategory.Q.obj E'.resolution) ≫
          φ ≫ (dmDerivedPullbackIdentityIso X.X hX.1).inv.app (pres.cotangentObject hX.1 hB.1) ≫
            (RelativeDmCotangentDescent hX.1 hX.1 hB.1 hB'.1
              (p'.left.vcomp i) p'.left (𝟙 X.X.toSchPseudofunctor) i eCell
              pres E'.presentation).val
        = ((dmDerivedPullbackIdentityIso X.X hX.1).hom.app (DerivedCategory.Q.obj E'.resolution) ≫
            φ) ≫ (dmDerivedPullbackIdentityIso X.X hX.1).inv.app (pres.cotangentObject hX.1 hB.1) ≫
            (RelativeDmCotangentDescent hX.1 hX.1 hB.1 hB'.1
              (p'.left.vcomp i) p'.left (𝟙 X.X.toSchPseudofunctor) i eCell
              pres E'.presentation).val := by
            simp only [Category.assoc]
      _ = ((dmStackDerivedPullback (𝟙 X.X) hX.1 hX.1).map φ ≫
            (dmDerivedPullbackIdentityIso X.X hX.1).hom.app (pres.cotangentObject hX.1 hB.1)) ≫
            (dmDerivedPullbackIdentityIso X.X hX.1).inv.app (pres.cotangentObject hX.1 hB.1) ≫
            (RelativeDmCotangentDescent hX.1 hX.1 hB.1 hB'.1
              (p'.left.vcomp i) p'.left (𝟙 X.X.toSchPseudofunctor) i eCell
              pres E'.presentation).val := by
            rw [hnat]
      _ = (dmStackDerivedPullback (𝟙 X.X) hX.1 hX.1).map φ ≫
            (RelativeDmCotangentDescent hX.1 hX.1 hB.1 hB'.1
              (p'.left.vcomp i) p'.left (𝟙 X.X.toSchPseudofunctor) i eCell
              pres E'.presentation).val := by
            simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  have hEtaleEq : behrendFantechiVirtualClass hX hB p E H =
      behrendFantechiVirtualClass hX hB'_alt p'_alt E' H'_alt :=
    behrendFantechiVirtualClass_etaleRelativeBase hX hB hB'_alt p p'_alt iOver eCell hiEtale
      E E' hCompat H H'_alt
  have hChangeEq : behrendFantechiVirtualClass hX hB' p' E' H' =
      behrendFantechiVirtualClass hX hB'_alt p'_alt E' H'_alt :=
    behrendFantechiVirtualClass_changeBaseMap hX hB' hB'_alt p' hp'_alt_w E' H'
  refine ⟨E, H, Iso.refl _, ?_, hChangeEq.trans hEtaleEq.symm⟩
  simp only [Iso.refl_hom, Category.id_comp]
  change φ = φ ≫ (dmCotangentIdentitySquareIso hX.1 hB.1 (p'.left.vcomp i) pres pres).hom
  rw [dmCotangentIdentitySquareIso_self hX.1 hB.1 (p'.left.vcomp i) pres, Category.comp_id]

/-- Reducing the relative base of a Behrend–Fantechi virtual class along a fibrewise equivalence
`i : B'.X ⟶ B.X` with `p.left = p'.left ≫ i`: if `E'.morphism` factors through an arrow
`φ : Q(E'.resolution) ⟶ L_{X/B}` followed by the change-of-base map of `trans₂`, then `φ`
defines a relative perfect obstruction theory `E` on `p : X ⟶ B` with the same Behrend–Fantechi
virtual class as `E'`. -/
theorem behrendFantechiVirtualClass_reduce_etale_base
    {K : Type} [Field K]
    {X B B' : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b)
    (p : StackOver.Hom X B) (p' : StackOver.Hom X B')
    (i : StackInGroupoids.Hom B'.X B.X)
    (hi : ∀ V, (i.app V).toFunctor.IsEquivalence)
    (he : p.left = p'.left.vcomp i)
    (E' : RelativePerfectObstructionTheory (X := X.X) (Y := B'.X) p'.left hX.1 hB'.1)
    (H' : BehrendFantechiConeWitness hX hB' p' E' r₁ r₀)
    (pres : RelativeDmCotangentPresentation (X := X.X) (S := B.X) p.left)
    (trans₂ : StackCotangentTransitivityForComposite (X := X.X) (B := B'.X) (S := B.X)
      p'.left i hX.1 hB'.1 hB.1 E'.presentation (he ▸ pres))
    (φ : DerivedCategory.Q.obj E'.resolution ⟶ pres.cotangentObject hX.1 hB.1)
    (hE' :
      have transport : ∀ {g g' : StackInGroupoids.Hom X.X B.X} (eqn : g = g')
          (P : RelativeDmCotangentPresentation g),
          P.cotangentObject hX.1 hB.1 =
            (eqn ▸ P : RelativeDmCotangentPresentation g').cotangentObject hX.1 hB.1 := by
        intro g g' eqn P
        cases eqn
        rfl
      E'.morphism = φ ≫ eqToHom (transport he pres) ≫
        relativeDmCotangentChangeBaseMap i _
          trans₂.chartComparison hX.1 hB'.1 hB.1) :
    ∃ (E : RelativePerfectObstructionTheory (X := X.X) (Y := B.X) p.left hX.1 hB.1)
      (H : BehrendFantechiConeWitness hX hB p E r₁ r₀)
      (eRes : DerivedCategory.Q.obj E.resolution ≅ DerivedCategory.Q.obj E'.resolution),
      eRes.hom ≫ φ =
        E.morphism ≫
          (dmCotangentIdentitySquareIso hX.1 hB.1
            (show StackInGroupoids.Hom X.X B.X from p.left) E.presentation pres).hom ∧
      behrendFantechiVirtualClass hX hB' p' E' H' =
        behrendFantechiVirtualClass hX hB p E H := by
  have hp_w : (p'.left.vcomp i).vcomp B.toBase = X.toBase := by
    rw [← he]
    exact Over.w p
  have hp_eq : p = Over.homMk (p'.left.vcomp i) hp_w := Over.OverMorphism.ext he
  subst hp_eq
  exact behrendFantechiVirtualClass_reduce_etale_base_aux hX hB hB' p' i hi hp_w E' H' pres
    trans₂ φ (by
      dsimp only at hE'
      rw [hE', eqToHom_refl]
      exact congrArg (φ ≫ ·) (Category.id_comp _))

/-- Public wrapper for rebuilding a `BehrendFantechiConeWitness` after a change of the structure
map of the base stack. -/
def coneWitnessChangeBaseMap_public
    {K : Type} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {B₀ : StackInGroupoids.{0}}
    {tb₁ tb₂ : StackInGroupoids.Hom B₀ (schemeStack (Spec (CommRingCat.of K)))}
    {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB₁ : SmoothAlgebraicStackOfDimension (⟨B₀, tb₁⟩ : StackOver (Spec (CommRingCat.of K))) b)
    (hB₂ : SmoothAlgebraicStackOfDimension (⟨B₀, tb₂⟩ : StackOver (Spec (CommRingCat.of K))) b)
    (p₁ : StackOver.Hom X (⟨B₀, tb₁⟩ : StackOver (Spec (CommRingCat.of K))))
    (hw₂ : p₁.left.vcomp tb₂ = X.toBase)
    (E : RelativePerfectObstructionTheory p₁.left hX.1 hB₁.1)
    (H : BehrendFantechiConeWitness hX hB₁ p₁ E r₁ r₀) :
    BehrendFantechiConeWitness hX hB₂
      (Over.homMk p₁.left hw₂ :
        StackOver.Hom X (⟨B₀, tb₂⟩ : StackOver (Spec (CommRingCat.of K)))) E r₁ r₀ :=
  coneWitnessChangeBaseMap hX hB₁ hB₂ p₁ hw₂ E H

/-- Public wrapper for the invariance of the Behrend–Fantechi class under a change of the
structure map of the base stack. -/
theorem behrendFantechiVirtualClass_changeBaseMap_public
    {K : Type} [Field K] {X : StackOver (Spec (CommRingCat.of K))}
    {B₀ : StackInGroupoids.{0}}
    {tb₁ tb₂ : StackInGroupoids.Hom B₀ (schemeStack (Spec (CommRingCat.of K)))}
    {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB₁ : SmoothAlgebraicStackOfDimension (⟨B₀, tb₁⟩ : StackOver (Spec (CommRingCat.of K))) b)
    (hB₂ : SmoothAlgebraicStackOfDimension (⟨B₀, tb₂⟩ : StackOver (Spec (CommRingCat.of K))) b)
    (p₁ : StackOver.Hom X (⟨B₀, tb₁⟩ : StackOver (Spec (CommRingCat.of K))))
    (hw₂ : p₁.left.vcomp tb₂ = X.toBase)
    (E : RelativePerfectObstructionTheory p₁.left hX.1 hB₁.1)
    (H : BehrendFantechiConeWitness hX hB₁ p₁ E r₁ r₀) :
    behrendFantechiVirtualClass hX hB₁ p₁ E H =
      behrendFantechiVirtualClass hX hB₂
        (Over.homMk p₁.left hw₂ :
          StackOver.Hom X (⟨B₀, tb₂⟩ : StackOver (Spec (CommRingCat.of K))))
        E (coneWitnessChangeBaseMap_public hX hB₁ hB₂ p₁ hw₂ E H) :=
  behrendFantechiVirtualClass_changeBaseMap hX hB₁ hB₂ p₁ hw₂ E H

end HodgeAtoms.Stack
