module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_public.sectionOrderChartTrivialization

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The pulled-back rational section on the chart, its representative, and the comparison
identifying the Zariski restriction of the pulled module with the restriction of `M`,
carrying the same trivializing generator to the pulled representative. -/
structure sectionOrderChartPulled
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
    (c2 : sectionOrderChartTrivialization Y W a M s hs D c) where
  pulled : rationalSection (schemeStack c.U)
    (rationalSectionPullbackTarget c.p c.hSchemeDM a.sourceWhole.isDeligneMumford M)
  pulled_eq : pulled =
    rationalSectionPullback c.p c.hSchemeDM a.sourceWhole.isDeligneMumford M c.fPts c.hfPts
      c.hfPtsEq c.hPullDense s
  pulledRep : rationalSectionRepresentative (schemeStack c.U)
    (rationalSectionPullbackTarget c.p c.hSchemeDM a.sourceWhole.isDeligneMumford M)
  pulledRep_eq : rationalSection.mk pulledRep = pulled
  hPulledChartMem :
    let q := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
    let V := zariskiRestrictionObj (schemeStack c.U).toSchPseudofunctor c.U q.v q.isEtale c2.O
    ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (t : T),
      dmFiniteTypeProperStacks.pointOfScheme (schemeStack c.U) T
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom g.hom) V.v) t ∈ pulledRep.denseOpen.val
  /-- Compare the Zariski restriction of the pulled module with restriction along `p`. -/
  pullbackComparison :
    let q := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
    ((zariskiRestriction (schemeStack c.U).toSchPseudofunctor c.U q.v q.isEtale).obj
      (rationalSectionPullbackTarget c.p c.hSchemeDM a.sourceWhole.isDeligneMumford M)).val ≅
      ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj M).val
  /-- The same generator represents the pulled-back rational section. -/
  hPulledGenerator :
    let q := ((schemeEtaleComparisonFunctor c.U).obj (Scheme.Etale.mk (𝟙 c.U))).object
    let V := zariskiRestrictionObj (schemeStack c.U).toSchPseudofunctor c.U q.v q.isEtale c2.O
    c2.hMchart.hom.app (op c2.O) (ULift.up (Scheme.Modules.trivializationGenerator c2.Mchart c2.e)) =
      pullbackComparison.hom.app (op c2.O) (pulledRep.sectionData.val (op ⟨V, hPulledChartMem⟩))


end HodgeAtoms.Stack.IntegralSubstack
