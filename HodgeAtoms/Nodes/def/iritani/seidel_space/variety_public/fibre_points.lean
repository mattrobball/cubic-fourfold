module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api

public noncomputable section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]
  (E : SeidelVariety k Y)

/-- A complex point of the Seidel variety `E_k(Y)` lies in the image of the fibre over `[1,0]`
if and only if its preimage in the Seidel space projects to `[1,0]`. -/
@[blueprint "HodgeAtoms.mem_range_points_seidelFibreZero_iff"]
theorem mem_range_points_seidelFibreZero_iff (z : ComplexPoint E.variety.over) :
    z ∈ Set.range (fun w => E.points (seidelFibreZero k (ComplexPoint Y.over) w)) ↔
      seidelProjection k (ComplexPoint Y.over) (E.points.symm z) =
        Projectivization.mk' ℂ seidelZeroVector := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [E.points.symm_apply_apply]
    exact seidelProjection_fibreZero k (ComplexPoint Y.over) w
  · intro hz
    obtain ⟨w, hw⟩ :=
      (mem_range_seidelFibreZero_iff k (ComplexPoint Y.over) (E.points.symm z)).mpr hz
    refine ⟨w, ?_⟩
    change E.points (seidelFibreZero k (ComplexPoint Y.over) w) = z
    rw [hw, E.points.apply_symm_apply]

/-- A complex point of the Seidel variety `E_k(Y)` lies in the image of the fibre over `[0,1]`
if and only if its preimage in the Seidel space projects to `[0,1]`. -/
@[blueprint "HodgeAtoms.mem_range_points_seidelFibreInfinity_iff"]
theorem mem_range_points_seidelFibreInfinity_iff (z : ComplexPoint E.variety.over) :
    z ∈ Set.range (fun w => E.points (seidelFibreInfinity k (ComplexPoint Y.over) w)) ↔
      seidelProjection k (ComplexPoint Y.over) (E.points.symm z) =
        Projectivization.mk' ℂ seidelInfinityVector := by
  constructor
  · rintro ⟨w, rfl⟩
    rw [E.points.symm_apply_apply]
    exact seidelProjection_fibreInfinity k (ComplexPoint Y.over) w
  · intro hz
    obtain ⟨w, hw⟩ :=
      (mem_range_seidelFibreInfinity_iff k (ComplexPoint Y.over) (E.points.symm z)).mpr hz
    refine ⟨w, ?_⟩
    change E.points (seidelFibreInfinity k (ComplexPoint Y.over) w) = z
    rw [hw, E.points.apply_symm_apply]

end HodgeAtoms

end
