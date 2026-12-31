module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_given
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_frame
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_stack_resolution_cutoff
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedEquivalence
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_image
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.minimal_ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tangent_condition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_chart_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_coordinates
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_evaluation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_arrow
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_smooth_collision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
public import Mathlib.RingTheory.Flat.LocallyFree
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_span
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.paired_span
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_value
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.native_sections
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

-- Instance synthesis must identify the small étale modules and the point ring
-- through the chart projections when elaborating the basis and evaluation.
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
attribute [local irreducible] Sheaf.modulePullback in
/-- Sections evaluated by an epic chart representative on a paired basis
span the conormal module of the affine chart. -/
theorem coneSpecialization_frameSpan
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hX hS p E r₁ r₀)
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (W : RelativeConeEmbeddingChart p.left) [IsAffine W.U] [IsAffine W.P]
    :
    let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
    let R := structureSheafCommRing X.X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject W).object
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX.1 hU
  let pull : Mod(X.X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX.1 hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  ∀ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj P.neg ⟶ M),
    isChartConormalEnd W.i I M modelM closed →
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) →
    Epi γ →
    letI := W.isClosedImmersion
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → (E.resolution.X (-1)).val.obj (op Z))
      (B : Module.Basis (ι) Γ(W.U, ⊤) (H.M₁.carrier.val.obj (op W.point)))
      (ub : ι → ModuleCat.sectionsSubmodule (etaleSectionsFunctor H.M₁.carrier Z))
      (_ : ∀ i, (ub i).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = B i)
      (_ : ∀ i h, evaluateSheafDualSection R (E.resolution.X (-1)) Z
        (y h) (H.dualIso₁.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection H.M₁ (op Z) (ub i))) =
          if i = h then 1 else 0),
    ∀ (w : P.neg.val.obj (op Z) → Γ(W.i.conormal.obj, ⊤)),
  let trivialChart := ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack W.U).toSchPseudofunctor W.U trivialChart.v trivialChart.isEtale
  let opens : W.U.Opens ≌ AsSmall.{1} W.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism W.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  ∀ (pt : (sectionPairPresheaf W.toSource Z hX.1 hU).obj (op (opensSite.obj ⊤))),
    (∃ f : ((sliceChartFunctor hX.1 Z).obj (opensSite.obj ⊤)).left ⟶ Z,
      f = ((sliceChartFunctor hX.1 Z).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) →
    (∀ t, γ.val.app (op (opensSite.obj ⊤))
        (etaleSectionPullbackPub W.toSource hX.1 hU P.neg Z (opensSite.obj ⊤) pt t) =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := W.isClosedImmersion; Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤ (w t)))))
    → Submodule.span Γ(W.U, ⊤) (Set.range fun i => w (y i)) = ⊤ := by
  intro P R Z hU hP RU η pull D M modelM I closed γ hend hrep hepi ι _ _ y B ub hub hpair w T O opens eps uD pt hpt ev
  have hz : IsAffineEtaleObject Z := isAffineEtaleObject_schemeChart W.toSource W.etale
  have hs := affineFrameSplitting hX.1 Z hz (E.resolution.X 0) E.finiteLocallyFreeZero
  let := W.isClosedImmersion
  have terms := coneSpecialization_chartTerms hX hS p E H κ W hs
  dsimp only at terms
  refine terms.2.2.elim fun A₁ ha => ha.elim fun B₁ hb => ?_
  let bA := hb.2.2.2.2.2.2.2.1.some
  refine (regularSpecialization_chartSectionEval hX.1 W).elim fun k hk₀ => ?_
  have hk := hk₀.1
  have sq := coneSpecialization_chartSquare hX hS p E H κ W M modelM I closed γ hend hrep
  dsimp only at sq
  refine sq.elim fun atlas sq => sq.elim fun Ω sq => sq.elim fun diff sq =>
    sq.2.elim fun t ht => ht.elim fun ht' ht => ht.elim fun a ha => ?_
  have hm : M.IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent _).prop_of_iso a.symm
      (regularSpecialization_nativeQC W.U W.i.conormal.obj W.i.conormal.property)
  have hp : pt.1 = EtaleSiteHom.φ ((sliceChartFunctor hX.1 Z).obj (O.obj ⊤)).hom :=
    hpt.elim fun f hf => hf.2.1.trans (congrArg EtaleSiteHom.φ hf.1)
  refine (regularSpecialization_markedCoordinates (X := X.X) (S := S.X) (p := p.left)
    hX.1 W P.neg k hk pt hp A₁ bA).elim fun l hv => ?_
  have hl := hv.1
  have el := hv.2
  have hkinv : ∀ r, k.symm r = chartRingSection X.X Z ((representedGlobalSectionsEvaluation W.U).symm r) := by
    intro r
    rw [chartRingSection_eq]
    simpa only [k.apply_symm_apply] using hk (k.symm r)
  have hy := coneSpecialization_pairedSpan (X := X.X) (S := S.X) (p := p.left) (A₁ := A₁) hX.1 P H.M₁ H.dualIso₁ W k hkinv y B ub hub hpair l hl
  refine coneSpecialization_chartSpan (U := W.U) (A := pull.obj P.neg) (M := M) terms.1 hm γ A₁ W.i.conormal.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf) W.i.conormalObjIsoPullbackKer
    bA modelM (fun j => l (y j)) (fun j => w (y j)) hy ?_
  intro j
  have hj := el (y j)
  have ej := ev (y j)
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact regularSpecialization_directValue W.U γ _ _ _ hj ej
end HodgeAtoms.Stack
