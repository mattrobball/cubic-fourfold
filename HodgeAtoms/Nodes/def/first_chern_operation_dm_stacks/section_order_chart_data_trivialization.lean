module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_module
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_public.sectionOrderChartTrivialization

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u


/-- Existence of the chart trivialization and representative for `s`. -/
@[blueprint "section_order_chart_data_trivialization"]
theorem sectionOrderChartTrivialization_exists
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source)
    (c : sectionOrderChartEtale Y W a D) :
    Nonempty (sectionOrderChartTrivialization Y W a M s hs D c) := by
  obtain ⟨Mchart, hMchart, hInvertible, _⟩ :=
    sectionOrderChartTrivializationModule_exists Y W a M D c
  letI : SheafOfModules.isInvertible c.U Mchart := hInvertible
  obtain ⟨O, hDense, sRep, sRep_eq, hChartMem, sChart, hChart, hNonvanishing⟩ :=
    sectionOrderChartTrivializationSection_exists Y W a M s hs D c Mchart hMchart
  obtain ⟨e, he⟩ := HodgeAtoms.exists_trivialization_generator_eq Mchart sChart hNonvanishing
  refine ⟨{
    Mchart := Mchart
    hMchart := hMchart
    hInvertible := hInvertible
    O := O
    e := e
    hDense := hDense
    sRep := sRep
    sRep_eq := sRep_eq
    hChartMem := hChartMem
    hGenerator := ?_
  }⟩
  exact (congrArg (fun x => hMchart.hom.app (op O) (ULift.up x)) he).trans hChart

end HodgeAtoms.Stack.IntegralSubstack
