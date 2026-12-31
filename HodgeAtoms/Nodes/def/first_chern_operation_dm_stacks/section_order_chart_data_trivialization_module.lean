module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_slice_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_module_large.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart_public.sectionOrderChartEtale
import Mathlib.Data.Int.Interval

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

@[blueprint "section_order_chart_data_trivialization_module"]
theorem sectionOrderChartTrivializationModule_exists
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (D : IntegralClosedSubstack a.source)
    (c : sectionOrderChartEtale Y W a D) :
    ∃ (Mchart : c.U.Modules)
      (hMchart : uliftModulePresheaf.{u + 1} _ Mchart.val ≅
        ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj M).val)
      (hInvertible : SheafOfModules.isInvertible c.U Mchart),
      True := by
  let hY : IsDeligneMumford a.source.X := a.sourceWhole.isDeligneMumford
  have hRank : EtaleModuleHasRank M 1 := by
    classical
    have hMInv : TauCeti.SheafOfModules.IsInvertible
        (R := structureSheaf a.source.X.toSchPseudofunctor) M := inferInstance
    obtain ⟨q, hq⟩ := hMInv.exists_isInvertible
    refine EtaleModuleHasRank.intro q hq.isLocallyFreeData ?_
    intro i
    let α := (q.generators i).I
    have hα_nonempty : Nonempty α := hq.basisNonempty i
    have hα_sub : Subsingleton α := hq.basisSubsingleton i
    refine ⟨Equiv.ofBijective (fun _ : α => (0 : Fin 1)) ?_⟩
    constructor
    · intro x y _
      exact hα_sub.elim _ _
    · intro j
      refine ⟨Classical.choice hα_nonempty, ?_⟩
      apply Fin.ext
      omega
  let hModel := projectiveBundleTestModule_native_exists hY M 1 hRank c.p
  let Mchart := hModel.some.model.obj
  obtain ⟨sliceIso⟩ := projectiveBundleTestEtalePullback_sliceComparison hY M c.p c.hp
  have hMchart : uliftModulePresheaf.{u + 1} _ Mchart.val ≅
      ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj M).val := by
    let hU := schemeStack_isDeligneMumford c.U
    let chart := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
    let toPulled := (SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison (schemeStack c.U)).inv).mapIso
        (projectiveBundleTestEtalePullbackIso hY M c.p)
    let forget := SheafOfModules.forget (c.U.ringCatSheaf)
    exact (Classical.choice hModel.some.restriction) ≪≫
      (forget.mapIso (eqToIso (projectiveBundleTestModuleLarge_eq hY M c.p))) ≪≫
      (forget.mapIso ((zariskiRestriction (schemeStack c.U).toSchPseudofunctor
        c.U chart.v chart.isEtale).mapIso toPulled)) ≪≫
      sectionOrderChartPulledModuleComparisonCanonicalIso hY hU c.p c.hp M sliceIso
  have hrank : ∀ x, hModel.some.model.rank x = 1 :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff
      hModel.some.model 1).1 hModel.some.rank
  have hInvertible : SheafOfModules.isInvertible c.U Mchart :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one
      hModel.some.model).2 hrank
  exact ⟨Mchart, hMchart, hInvertible, True.intro⟩

end HodgeAtoms.Stack.IntegralSubstack
