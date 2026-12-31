module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_chart_mem
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_public.sectionOrderChartPulled

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u


/-- Existence of the pulled-back chart data. -/
@[blueprint "section_order_chart_data_pulled"]
theorem sectionOrderChartPulled_exists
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
    (c2 : sectionOrderChartTrivialization Y W a M s hs D c) :
    Nonempty (sectionOrderChartPulled Y W a M s hs D c c2) := by
  let pulled := rationalSectionPullback c.p c.hSchemeDM a.sourceWhole.isDeligneMumford M
    c.fPts c.hfPts c.hfPtsEq c.hPullDense s
  let pulledRep := rationalSectionRepresentative.pullback c.p c.hSchemeDM
    a.sourceWhole.isDeligneMumford M c.fPts c.hfPts c.hfPtsEq c.hPullDense c2.sRep
  have hPulledChartMem := sectionOrderChartPulled_chartMem Y W a M s hs D c c2
  obtain ⟨pullbackComparison, hPulledGenerator⟩ :=
    sectionOrderChartPulled_moduleCompat Y W a M s hs D c c2 hPulledChartMem
  refine ⟨{
    pulled := pulled
    pulled_eq := rfl
    pulledRep := pulledRep
    pulledRep_eq := by
      dsimp [pulled, pulledRep, rationalSectionPullback]
      calc
        rationalSection.mk (rationalSectionRepresentative.pullback c.p c.hSchemeDM
            a.sourceWhole.isDeligneMumford M c.fPts c.hfPts c.hfPtsEq c.hPullDense c2.sRep) =
          rationalSection.lift
            (fun r => rationalSection.mk (rationalSectionRepresentative.pullback c.p
              c.hSchemeDM a.sourceWhole.isDeligneMumford M c.fPts c.hfPts c.hfPtsEq
              c.hPullDense r))
            (fun x y h => rationalSection.sound
              (rationalSectionRepresentative.pullback_germ c.p c.hSchemeDM
                a.sourceWhole.isDeligneMumford M c.fPts c.hfPts c.hfPtsEq c.hPullDense x y h))
            (rationalSection.mk c2.sRep) := by
              rw [rationalSection.lift_mk]
        _ = rationalSection.lift
            (fun r => rationalSection.mk (rationalSectionRepresentative.pullback c.p
              c.hSchemeDM a.sourceWhole.isDeligneMumford M c.fPts c.hfPts c.hfPtsEq
              c.hPullDense r))
            (fun x y h => rationalSection.sound
              (rationalSectionRepresentative.pullback_germ c.p c.hSchemeDM
                a.sourceWhole.isDeligneMumford M c.fPts c.hfPts c.hfPtsEq c.hPullDense x y h))
            s := congrArg (rationalSection.lift _ _) c2.sRep_eq
    hPulledChartMem := hPulledChartMem
    pullbackComparison := pullbackComparison
    hPulledGenerator := hPulledGenerator
  }⟩

end HodgeAtoms.Stack.IntegralSubstack
