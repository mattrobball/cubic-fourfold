module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.value
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_public.sectionOrderChartTrivialization

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The chart module comparison identifies the pulled representative with the original
trivializing generator. -/
@[blueprint "section_order_chart_data_pulled_module_compat"]
theorem sectionOrderChartPulled_moduleCompat
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source)
    (c : sectionOrderChartEtale Y W a D)
    (c2 : sectionOrderChartTrivialization Y W a M s hs D c)
    (hPulledChartMem :
      let q := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
      let V := zariskiRestrictionObj (schemeStack c.U).toSchPseudofunctor c.U q.v q.isEtale c2.O
      ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
        dmFiniteTypeProperStacks.pointOfScheme (schemeStack c.U) T
          (Pseudofunctor.StrongTrans.vcomp
            (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈
          (rationalSectionRepresentative.pullback c.p c.hSchemeDM
            a.sourceWhole.isDeligneMumford M c.fPts c.hfPts c.hfPtsEq c.hPullDense c2.sRep).1.1) :
    ∃ (e :
      let q := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
      ((zariskiRestriction (schemeStack c.U).toSchPseudofunctor c.U q.v q.isEtale).obj
        (rationalSectionPullbackTarget c.p c.hSchemeDM a.sourceWhole.isDeligneMumford M)).val ≅
      ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj M).val),
      let q := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
      let V := zariskiRestrictionObj (schemeStack c.U).toSchPseudofunctor c.U q.v q.isEtale c2.O
      c2.hMchart.hom.app (op c2.O)
          (ULift.up (Scheme.Modules.trivializationGenerator c2.Mchart c2.e)) =
        e.hom.app (op c2.O)
          ((rationalSectionRepresentative.pullback c.p c.hSchemeDM
            a.sourceWhole.isDeligneMumford M c.fPts c.hfPts c.hfPtsEq c.hPullDense c2.sRep).2.1
          (op ⟨V, hPulledChartMem⟩)) := by
  obtain ⟨e, he⟩ := sectionOrderChartPulledRepresentative_value
    a.sourceWhole.isDeligneMumford c.hSchemeDM c.p c.hp M c2.sRep
    c.fPts c.hfPts c.hfPtsEq c.hPullDense
  exact ⟨e, c2.hGenerator.trans (eq_of_heq (he c2.O c2.hChartMem hPulledChartMem)).symm⟩

end HodgeAtoms.Stack.IntegralSubstack
