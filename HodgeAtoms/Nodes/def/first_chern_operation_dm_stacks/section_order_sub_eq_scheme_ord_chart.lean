module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart_public.sectionOrderChartEtale
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_public.sectionOrderChartTrivialization
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_public.rationalSectionDivisor
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_module
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_section
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_independent
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
import HodgeAtoms.Nodes.«def».chow.unit_trivializationGeneratorRationalUnit_self
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- On a common étale chart over the generic point of an integral closed substack `D` of the
normalization source, with trivializations of the same chart module representing `t₁` and
`t₂`, both section orders are the coefficients of the corresponding scheme section divisors
(independence of chart data), and their difference is Mathlib's scheme order at the chart
point of the explicit ratio of the two trivializations: the chart ratio whose scheme divisor
is the difference of the two scheme section divisors. -/
@[blueprint "section_order_sub_eq_scheme_ord_chart"]
theorem sectionOrderSub_eq_schemeOrd_chart
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (t₁ t₂ : rationalSection a.source.X M)
    (ht₁ : t₁ ≠ zeroRationalSection a.source.X M)
    (ht₂ : t₂ ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source) :
    ∃ (c : sectionOrderChartEtale Y W a D)
      (triv₁ : sectionOrderChartTrivialization Y W a M t₁ ht₁ D c)
      (triv₂ : sectionOrderChartTrivialization Y W a M t₂ ht₂ D c)
      (hM : triv₁.Mchart = triv₂.Mchart)
      (_hMiso : hM ▸ triv₁.hMchart = triv₂.hMchart),
      letI : IsIntegral c.U := c.hIntegral
      letI : IsLocallyNoetherian c.U := c.hLocallyNoetherian
      letI : SheafOfModules.isInvertible c.U triv₁.Mchart := triv₁.hInvertible
      letI : SheafOfModules.isInvertible c.U triv₂.Mchart := triv₂.hInvertible
      letI : Nonempty triv₁.O := triv₁.hDense.nonempty.to_subtype
      letI : Nonempty triv₂.O := triv₂.hDense.nonempty.to_subtype
      sectionOrder Y W a M t₁ ht₁ D =
        HodgeAtoms.Chow.rationalSectionDivisor triv₁.Mchart triv₁.e triv₁.hDense c.u ∧
      sectionOrder Y W a M t₂ ht₂ D =
        HodgeAtoms.Chow.rationalSectionDivisor triv₂.Mchart triv₂.e triv₂.hDense c.u ∧
      sectionOrder Y W a M t₁ ht₁ D - sectionOrder Y W a M t₂ ht₂ D =
        Scheme.ord
          ((Scheme.Modules.trivializationGeneratorRationalUnit triv₂.Mchart triv₂.e
              triv₂.hDense triv₂.e *
            (Scheme.Modules.trivializationGeneratorRationalUnit triv₁.Mchart triv₁.e
              triv₁.hDense (hM.symm ▸ triv₂.e))⁻¹ : c.U.functionFieldˣ) :
            c.U.functionField) c.u := by
  obtain ⟨c⟩ := sectionOrderChartEtale_exists Y W a D
  obtain ⟨Mchart, hMchart, hInvertible, -⟩ :=
    sectionOrderChartTrivializationModule_exists Y W a M D c
  letI : SheafOfModules.isInvertible c.U Mchart := hInvertible
  obtain ⟨O₁, hDense₁, sRep₁, sRep_eq₁, hChartMem₁, sChart₁, hChart₁, hNonvan₁⟩ :=
    sectionOrderChartTrivializationSection_exists Y W a M t₁ ht₁ D c Mchart hMchart
  obtain ⟨e₁, he₁⟩ := HodgeAtoms.exists_trivialization_generator_eq Mchart sChart₁ hNonvan₁
  let triv₁ : sectionOrderChartTrivialization Y W a M t₁ ht₁ D c :=
    { Mchart := Mchart
      hMchart := hMchart
      hInvertible := hInvertible
      O := O₁
      e := e₁
      hDense := hDense₁
      sRep := sRep₁
      sRep_eq := sRep_eq₁
      hChartMem := hChartMem₁
      hGenerator := (congrArg (fun x => hMchart.hom.app (op O₁) (ULift.up x)) he₁).trans hChart₁ }
  obtain ⟨O₂, hDense₂, sRep₂, sRep_eq₂, hChartMem₂, sChart₂, hChart₂, hNonvan₂⟩ :=
    sectionOrderChartTrivializationSection_exists Y W a M t₂ ht₂ D c Mchart hMchart
  obtain ⟨e₂, he₂⟩ := HodgeAtoms.exists_trivialization_generator_eq Mchart sChart₂ hNonvan₂
  let triv₂ : sectionOrderChartTrivialization Y W a M t₂ ht₂ D c :=
    { Mchart := Mchart
      hMchart := hMchart
      hInvertible := hInvertible
      O := O₂
      e := e₂
      hDense := hDense₂
      sRep := sRep₂
      sRep_eq := sRep_eq₂
      hChartMem := hChartMem₂
      hGenerator := (congrArg (fun x => hMchart.hom.app (op O₂) (ULift.up x)) he₂).trans hChart₂ }
  obtain ⟨pulled₁⟩ := sectionOrderChartPulled_exists Y W a M t₁ ht₁ D c triv₁
  obtain ⟨pulled₂⟩ := sectionOrderChartPulled_exists Y W a M t₂ ht₂ D c triv₂
  let data₁ : sectionOrderChartData Y W a M t₁ ht₁ D :=
    { etale := c, triv := triv₁, pulledData := pulled₁ }
  let data₂ : sectionOrderChartData Y W a M t₂ ht₂ D :=
    { etale := c, triv := triv₂, pulledData := pulled₂ }
  refine ⟨c, triv₁, triv₂, rfl, rfl, ?_, ?_, ?_⟩
  · exact sectionOrderChartData_independent Y W a M t₁ ht₁ D _ data₁
  · exact sectionOrderChartData_independent Y W a M t₂ ht₂ D _ data₂
  · haveI : IsIntegral c.U := c.hIntegral
    haveI : IsLocallyNoetherian c.U := c.hLocallyNoetherian
    haveI : SheafOfModules.isInvertible c.U Mchart := hInvertible
    haveI : Nonempty O₁ := hDense₁.nonempty.to_subtype
    haveI : Nonempty O₂ := hDense₂.nonempty.to_subtype
    show sectionOrder Y W a M t₁ ht₁ D - sectionOrder Y W a M t₂ ht₂ D =
      Scheme.ord (((Scheme.Modules.trivializationGeneratorRationalUnit Mchart e₂ hDense₂ e₂ *
        (Scheme.Modules.trivializationGeneratorRationalUnit Mchart e₁ hDense₁ e₂)⁻¹ :
          c.U.functionFieldˣ) : c.U.functionField)) c.u
    have h1 : sectionOrder Y W a M t₁ ht₁ D =
        HodgeAtoms.Chow.rationalSectionDivisor Mchart e₁ hDense₁ c.u :=
      sectionOrderChartData_independent Y W a M t₁ ht₁ D _ data₁
    have h2 : sectionOrder Y W a M t₂ ht₂ D =
        HodgeAtoms.Chow.rationalSectionDivisor Mchart e₂ hDense₂ c.u :=
      sectionOrderChartData_independent Y W a M t₂ ht₂ D _ data₂
    have key : ∀ (V : c.U.Opens) [Nonempty V]
        (t : _root_.SheafOfModules.free (R := c.U.ringCatSheaf.over V) PUnit ≅
          Mchart.over V),
        Scheme.Modules.trivializationGeneratorRationalUnit Mchart e₁ hDense₁ t *
          Scheme.Modules.trivializationGeneratorRationalUnit Mchart e₂ hDense₂ e₁ =
        Scheme.Modules.trivializationGeneratorRationalUnit Mchart e₂ hDense₂ t *
          Scheme.Modules.trivializationGeneratorRationalUnit Mchart e₁ hDense₁ e₁ := by
      intro V _ t
      have : Nonempty (V ⊓ O₁ : c.U.Opens) := TopologicalSpace.Opens.nonempty_coeSort.mpr
        (hDense₁.inter_open_nonempty V V.isOpen
          (TopologicalSpace.Opens.nonempty_coeSort.mp ‹_›))
      obtain ⟨u, hu, -⟩ :=
        AlgebraicGeometry.Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul
          Mchart t e₁ (CategoryTheory.homOfLE inf_le_left) (CategoryTheory.homOfLE inf_le_right)
      have h₁ := congrArg
        (AlgebraicGeometry.Scheme.Modules.rationalFunction Mchart e₁ hDense₁ (V ⊓ O₁)) hu
      have h₂ := congrArg
        (AlgebraicGeometry.Scheme.Modules.rationalFunction Mchart e₂ hDense₂ (V ⊓ O₁)) hu
      rw [AlgebraicGeometry.Scheme.Modules.rationalFunction_smul,
        AlgebraicGeometry.Scheme.Modules.rationalFunction_map,
        AlgebraicGeometry.Scheme.Modules.rationalFunction_map,
        ← AlgebraicGeometry.Scheme.Modules.coe_trivializationGeneratorRationalUnit,
        ← AlgebraicGeometry.Scheme.Modules.coe_trivializationGeneratorRationalUnit] at h₁ h₂
      ext
      rw [Units.val_mul, Units.val_mul, h₁, h₂]
      ring
    have hself₁ := HodgeAtoms.Chow.trivializationGeneratorRationalUnit_self Mchart e₁ hDense₁
    have hself₂ := HodgeAtoms.Chow.trivializationGeneratorRationalUnit_self Mchart e₂ hDense₂
    obtain ⟨V, t, hxV⟩ := AlgebraicGeometry.Scheme.Modules.exists_mem_trivialization Mchart c.u
    haveI : Nonempty V := ⟨⟨c.u, hxV⟩⟩
    have ht := key V t
    have he := key O₂ e₂
    rw [hself₁, mul_one] at ht
    rw [hself₂, hself₁, mul_one] at he
    have h2e1 : Scheme.Modules.trivializationGeneratorRationalUnit Mchart e₂ hDense₂ e₁ =
        (Scheme.Modules.trivializationGeneratorRationalUnit Mchart e₁ hDense₁ e₂)⁻¹ :=
      eq_inv_of_mul_eq_one_right he
    have hunit : (Scheme.Modules.trivializationGeneratorRationalUnit Mchart e₂ hDense₂ t *
        (Scheme.Modules.trivializationGeneratorRationalUnit Mchart e₁ hDense₁ t)⁻¹ :
        c.U.functionFieldˣ) =
        Scheme.Modules.trivializationGeneratorRationalUnit Mchart e₂ hDense₂ e₂ *
          (Scheme.Modules.trivializationGeneratorRationalUnit Mchart e₁ hDense₁ e₂)⁻¹ := by
      rw [hself₂, one_mul, ← ht, h2e1]
      have hcomm : ∀ (a b : c.U.functionFieldˣ), (a * b⁻¹) * a⁻¹ = b⁻¹ := by
        intro a b
        rw [mul_comm a b⁻¹, mul_assoc, mul_inv_cancel, mul_one]
      exact hcomm _ _
    rw [h1, h2,
      HodgeAtoms.Chow.rationalSectionDivisor_apply Mchart e₁ hDense₁ t hxV,
      HodgeAtoms.Chow.rationalSectionDivisor_apply Mchart e₂ hDense₂ t hxV, ← hunit,
      Units.val_mul, Scheme.ord_mul (Units.ne_zero _) (Units.ne_zero _),
      Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, Scheme.ord_inv, Scheme.ord_inv]
    ring

end HodgeAtoms.Stack
