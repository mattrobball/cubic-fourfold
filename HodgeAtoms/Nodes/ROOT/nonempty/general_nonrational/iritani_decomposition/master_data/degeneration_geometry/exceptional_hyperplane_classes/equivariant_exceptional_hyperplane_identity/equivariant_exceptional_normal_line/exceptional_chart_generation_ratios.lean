module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Composite.ChartIdeal
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Exceptional
public import Hironaka.Scheme.BlowUp.AffineBlowUp.Universal.Membership
public import Hironaka.Scheme.BlowUp.Glue.BlowUp

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- On the Rees chart of any element of an ideal sheaf, the exceptional ideal is generated
by the chart generator, the generator is a nonzerodivisor, and the algebra map and chart
overlaps are given by the Rees ratios. -/
@[blueprint "exceptional_chart_generation_ratios"]
theorem exceptional_chart_generation_ratios {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (m : I.ideal U) :
    let R := Γ(X, U)
    let A := affineBlowUpAlgebra (I.ideal U) m
    let chart := Scheme.IdealSheafData.blowUp.chart I U m
    let g := affineBlowUp.chartGenerator (I.ideal U) m
    (I.exceptionalDivisor.comap chart).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {g} ∧
    g ∈ nonZeroDivisors Γ(Spec (.of A), ⊤) ∧
    ∀ n : I.ideal U,
      algebraMap R A n = algebraMap R A m * affineBlowUpAlgebra.ratio (I.ideal U) m n ∧
      affineBlowUp.chart (I.ideal U) m ⁻¹ᵁ
        (affineBlowUp.chart (I.ideal U) n).opensRange =
          PrimeSpectrum.basicOpen (affineBlowUpAlgebra.ratio (I.ideal U) m n) := by
  intro R A chart g
  refine ⟨?_, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.blowUp.comap_exceptionalDivisor_chart,
      specIdealSheaf_ideal_top, Ideal.map_span, Set.image_singleton]
  · exact affineBlowUp.chartGenerator_mem_nonZeroDivisors (I.ideal U) m
  · intro n
    exact ⟨algebraMap_eq_mul_ratio (I := I.ideal U) (b := m) (a := n),
      affineBlowUp.chart_preimage_chart (I := I.ideal U) m n⟩

end HodgeAtoms
