module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.chart
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.chart

public noncomputable section

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- Every point of the zero chart has a representative with first coordinate nonzero. -/
@[blueprint "HodgeAtoms.seidelChartZero_exists_mk"]
theorem seidelChartZero_exists_mk (e : ↥(seidelChartZero k Y)) :
    ∃ (v : SeidelVector) (y : Y) (hv : v.val 0 ≠ 0), e.val = seidelMk k v y := by
  obtain ⟨⟨v, y⟩, hv0, hv⟩ := e.2
  exact ⟨v, y, hv0, hv.symm⟩

/-- Every point of the infinity chart has a representative with second coordinate nonzero. -/
@[blueprint "HodgeAtoms.seidelChartInfinity_exists_mk"]
theorem seidelChartInfinity_exists_mk (e : ↥(seidelChartInfinity k Y)) :
    ∃ (v : SeidelVector) (y : Y) (hv : v.val 1 ≠ 0), e.val = seidelMk k v y := by
  obtain ⟨⟨v, y⟩, hv1, hv⟩ := e.2
  exact ⟨v, y, hv1, hv.symm⟩

end

end HodgeAtoms
