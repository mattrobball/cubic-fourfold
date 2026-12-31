module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules

import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.comparison
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.section_order_chart_slice_comparison_normalized_preserving

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The section law for a specified étale slice comparison. -/
def SectionOrderChartSliceComparisonPreservesSections
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {U : Scheme.{u}} (hU : IsDeligneMumford (schemeStack U))
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (e :
      let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
        { V := AlgSpace.ofScheme.obj U, v := p, isEtale := hp }
      let G := (normalChartSliceModules hX Z).obj
        ((SheafOfModules.overFunctor
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Z).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj M))
      projectiveBundleTestEtalePullback hX M p ≅ G) : Prop :=
    ∀ (r : rationalSectionRepresentative X M)
    (fPts : dmFiniteTypeProperStacks.points (schemeStack U) →
      dmFiniteTypeProperStacks.points X)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack U))
      (dmFiniteTypeProperStacks.pointsTopology X) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (schemeStack U)) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) T t x) =
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp t p) x)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack U)) (fPts ⁻¹' A)),
    ∀ (O : U.Opens)
      (hOriginalMem :
        let V := zariskiRestrictionObj X.toSchPseudofunctor U p hp O
        ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (x : T),
          dmFiniteTypeProperStacks.pointOfScheme X T
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) x ∈ r.1.1)
      (hPulledMem :
        let q := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
        let V := zariskiRestrictionObj (schemeStack U).toSchPseudofunctor U q.v q.isEtale O
        ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (x : T),
          dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) T
            (Pseudofunctor.StrongTrans.vcomp
              (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) x ∈
            (rationalSectionRepresentative.pullback p hU hX M fPts hfPts hfPtsEq
              hPullDense r).1.1),
      let q := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
      let V := zariskiRestrictionObj (schemeStack U).toSchPseudofunctor U q.v q.isEtale O
      let V' := zariskiRestrictionObj X.toSchPseudofunctor U p hp O
      HEq (((SheafOfModules.forget (U.ringCatSheaf)).mapIso
        ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).mapIso
          ((SheafOfModules.restrictScalars
            (structureSheafComparison (schemeStack U)).inv).mapIso
            e))).hom.app (op O)
        (((SheafOfModules.forget (U.ringCatSheaf)).mapIso
          ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).mapIso
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison (schemeStack U)).inv).mapIso
              (HodgeAtoms.Stack.projectiveBundleTestEtalePullbackIso hX M p).symm))).hom.app
          (op O)
          ((rationalSectionRepresentative.pullback p hU hX M fPts hfPts hfPtsEq
            hPullDense r).2.1 (op ⟨V, hPulledMem⟩))))
        (r.2.1 (op ⟨V', hOriginalMem⟩))

/-- A single slice transport preserves the pullback-unit evaluation on every common chart open. -/
@[blueprint "section_order_chart_slice_comparison_preserving_sections"]
theorem sectionOrderChartSliceComparison_preserving_sections
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {U : Scheme.{u}} (hU : IsDeligneMumford (schemeStack U))
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      { V := AlgSpace.ofScheme.obj U, v := p, isEtale := hp }
    let G := (normalChartSliceModules hX Z).obj
      ((SheafOfModules.overFunctor
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Z).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj M))
    let A := projectiveBundleTestEtalePullback hX M p
    ∃ e : A ≅ G,
      SectionOrderChartSliceComparisonPreservesSections hX hU p hp M e := by
  intro Z G A
  obtain ⟨Φ, hΦ⟩ := sectionOrderChartSliceComparison_normalized hX p hp
  refine ⟨HodgeAtoms.Stack.projectiveBundleTestEtalePullbackIso hX M p ≪≫ Φ.app _, ?_⟩
  intro r fPts hfPts hfPtsEq hPullDense O hOriginalMem hPulledMem
  exact sectionOrderChartSliceComparison_normalized_preserving hX hU p hp M Φ hΦ
    r fPts hfPts hfPtsEq hPullDense O hOriginalMem hPulledMem

/-- There is a chart module comparison, compatible with the pullback unit, under which the
pulled representative evaluates to the original representative on every Zariski open of the
chart. -/
@[blueprint "section_order_chart_pulled_module_comparison_value"]
theorem sectionOrderChartPulledRepresentative_value
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {U : Scheme.{u}} (hU : IsDeligneMumford (schemeStack U))
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor))
    (r : rationalSectionRepresentative X M)
    (fPts : dmFiniteTypeProperStacks.points (schemeStack U) →
      dmFiniteTypeProperStacks.points X)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack U))
      (dmFiniteTypeProperStacks.pointsTopology X) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (schemeStack U)) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) T t x) =
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp t p) x)
    (hPullDense : ∀ A : Set (dmFiniteTypeProperStacks.points X),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack U)) (fPts ⁻¹' A)) :
    let q := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let originalSite := zariskiRestrictionObj X.toSchPseudofunctor U p hp
    let pulledSite := zariskiRestrictionObj (schemeStack U).toSchPseudofunctor U q.v q.isEtale
    let pulledRep := rationalSectionRepresentative.pullback p hU hX M fPts hfPts hfPtsEq hPullDense r
    ∃ φ : ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).obj
          (rationalSectionPullbackTarget p hU hX M)).val ≅
        ((zariskiRestriction X.toSchPseudofunctor U p hp).obj M).val,
      ∀ (O : U.Opens)
        (hOriginalMem : let V := originalSite O
          ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (x : T),
            dmFiniteTypeProperStacks.pointOfScheme X T
              (Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) x ∈ r.1.1)
        (hPulledMem : let V := pulledSite O
          ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (x : T),
            dmFiniteTypeProperStacks.pointOfScheme (schemeStack U) T
              (Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) x ∈ pulledRep.1.1),
        HEq (φ.hom.app (op O) (pulledRep.2.1 (op ⟨pulledSite O, hPulledMem⟩)))
          (r.2.1 (op ⟨originalSite O, hOriginalMem⟩)) := by
  intro q originalSite pulledSite pulledRep
  let witness := sectionOrderChartSliceComparison_preserving_sections hX hU p hp M
  let e := witness.choose
  have he := witness.choose_spec
  refine ⟨sectionOrderChartPulledModuleComparisonCanonicalIso hX hU p hp M e, ?_⟩
  intro O hOriginalMem hPulledMem
  have hSlice := he r fPts hfPts hfPtsEq hPullDense O hOriginalMem hPulledMem
  as_aux_lemma =>
    let pulled := pulledRep.2.1 (op ⟨pulledSite O, hPulledMem⟩)
    have hChart := sectionOrderChartPulledModuleComparisonCanonicalIso_app hX hU p hp M e O pulled
    exact hChart.trans hSlice

end HodgeAtoms.Stack.IntegralSubstack
