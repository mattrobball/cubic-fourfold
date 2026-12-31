module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_identity_restriction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SealedSheafification

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Transport a supplied slice comparison to the Zariski site of the identity chart. -/
@[blueprint "section_order_chart_slice_comparison_choice"]
private noncomputable def sectionOrderChartSliceComparison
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
    let q := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    ∀ (_ : projectiveBundleTestEtalePullback hX M p ≅ G),
      ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).obj
        (rationalSectionPullbackTarget p hU hX M)).val ≅
      ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).obj
        ((SheafOfModules.restrictScalars
          (structureSheafComparison (schemeStack U)).inv).obj G)).val := by
  intro Z G q e
  let restrict := zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale
  let forget := SheafOfModules.forget (U.ringCatSheaf)
  let transport := SheafOfModules.restrictScalars.{u + 1}
    (structureSheafComparison (schemeStack U)).inv
  exact (forget.mapIso (restrict.mapIso (transport.mapIso
      (HodgeAtoms.Stack.projectiveBundleTestEtalePullbackIso hX M p).symm))) ≪≫
    (forget.mapIso (restrict.mapIso (transport.mapIso e)))

/-- The identity-chart comparison is determined by its action on all sections. -/
private theorem sectionOrderChartIdentityRestriction_existsUnique
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {U : Scheme.{u}} (_hU : IsDeligneMumford (schemeStack U))
    (p : StackInGroupoids.Hom (schemeStack U) X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (M : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)) :
    let Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      { V := AlgSpace.ofScheme.obj U, v := p, isEtale := hp }
    let G := (normalChartSliceModules hX Z).obj
      ((SheafOfModules.overFunctor
        (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) Z).obj
        ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj M))
    let q := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let A := ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).obj
      ((SheafOfModules.restrictScalars
        (structureSheafComparison (schemeStack U)).inv).obj G)).val
    let B := ((zariskiRestriction X.toSchPseudofunctor U p hp).obj M).val
    let compatible := fun (e : A ≅ B) =>
      ∀ (O : U.Opens) (s : A.obj (op O)), HEq (e.hom.app (op O) s) s
    ∃! e : A ≅ B, compatible e := by
  intro Z G q A B compatible
  have isoExt {P Q : PresheafOfModules.{u + 1} U.ringCatSheaf.obj}
      (f e : P ≅ Q)
      (h : ∀ (W : U.Opensᵒᵖ) (x : P.obj W), f.hom.app W x = e.hom.app W x) :
      f = e :=
    Iso.ext (PresheafOfModules.hom_ext fun W => ModuleCat.hom_ext (LinearMap.ext (h W)))
  obtain ⟨e, he⟩ := projectiveBundleTestEtalePullback_identityRestriction hX M p hp
  refine ⟨e, he, ?_⟩
  intro f hf
  refine isoExt f e fun W x => ?_
  obtain ⟨O⟩ := W
  have hf' := hf O x
  have he' := he O x
  exact eq_of_heq (hf'.trans he'.symm)

/-- Fix the identity-chart comparison preserving the underlying sections on every open. -/
@[blueprint "section_order_chart_identity_restriction_choice"]
private noncomputable def sectionOrderChartIdentityRestriction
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
    let q := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let A := ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).obj
      ((SheafOfModules.restrictScalars
        (structureSheafComparison (schemeStack U)).inv).obj G)).val
    let B := ((zariskiRestriction X.toSchPseudofunctor U p hp).obj M).val
    A ≅ B :=
  (sectionOrderChartIdentityRestriction_existsUnique hX hU p hp M).exists.choose

/-- Compose the supplied slice comparison on the identity chart with the unique
section-preserving comparison to the direct Zariski restriction. -/
@[blueprint "section_order_chart_pulled_module_comparison_iso"]
noncomputable def sectionOrderChartPulledModuleComparisonCanonicalIso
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
    let q := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    ∀ (_ : projectiveBundleTestEtalePullback hX M p ≅ G),
      ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).obj
        (rationalSectionPullbackTarget p hU hX M)).val ≅
      ((zariskiRestriction X.toSchPseudofunctor U p hp).obj M).val := by
  intro Z G q e
  exact sectionOrderChartSliceComparison hX hU p hp M e ≪≫
    sectionOrderChartIdentityRestriction hX hU p hp M

/-- The identity-restriction comparison sends the section read in the slice module
to the same section in the direct Zariski restriction. -/
@[blueprint "HodgeAtoms.Stack.IntegralSubstack.sectionOrderChartPulledModuleComparisonCanonicalIso_identity_value"]
private theorem sectionOrderChartPulledModuleComparisonCanonicalIso_identity_value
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
    let q := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let A := ((zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale).obj
      ((SheafOfModules.restrictScalars
        (structureSheafComparison (schemeStack U)).inv).obj G)).val
    ∀ (O : U.Opens) (s : A.obj (op O)),
      HEq ((sectionOrderChartIdentityRestriction hX hU p hp M).hom.app (op O) s) s := by
  intro Z G q A O s
  unfold sectionOrderChartIdentityRestriction
  exact (sectionOrderChartIdentityRestriction_existsUnique hX hU p hp M).exists.choose_spec O s

/-- The chart comparison evaluates by undoing the étale-pullback comparison
and applying the slice comparison. The final identity restriction preserves the element. -/
theorem sectionOrderChartPulledModuleComparisonCanonicalIso_app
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
    let q := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
    let restrict := zariskiRestriction (schemeStack U).toSchPseudofunctor U q.v q.isEtale
    let forget := SheafOfModules.forget (U.ringCatSheaf)
    let transport := SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison (schemeStack U)).inv
    let undo := forget.mapIso (restrict.mapIso (transport.mapIso
      (HodgeAtoms.Stack.projectiveBundleTestEtalePullbackIso hX M p).symm))
    ∀ (e : projectiveBundleTestEtalePullback hX M p ≅ G) (O : U.Opens)
      (s : ((restrict.obj (rationalSectionPullbackTarget p hU hX M)).val.obj (op O))),
      let slice := forget.mapIso (restrict.mapIso (transport.mapIso e))
      HEq ((sectionOrderChartPulledModuleComparisonCanonicalIso hX hU p hp M e).hom.app (op O) s)
        (slice.hom.app (op O) (undo.hom.app (op O) s)) := by
  intro Z G q restrict forget transport undo e O s slice
  let identity := sectionOrderChartIdentityRestriction hX hU p hp M
  have h := sectionOrderChartPulledModuleComparisonCanonicalIso_identity_value hX hU p hp M O
    (slice.hom.app (op O) (undo.hom.app (op O) s))
  have hOuter := Stacks.PresheafOfModules.comp_app_apply (undo ≪≫ slice).hom identity.hom (op O) s
  have hInner := Stacks.PresheafOfModules.comp_app_apply undo.hom slice.hom (op O) s
  have hComposite := hOuter.trans (congrArg (fun t => identity.hom.app (op O) t) hInner)
  unfold sectionOrderChartPulledModuleComparisonCanonicalIso sectionOrderChartSliceComparison
  dsimp only []
  exact (heq_of_eq hComposite).trans h

end HodgeAtoms.Stack.IntegralSubstack
