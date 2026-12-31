module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.fibre_inclusions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.puncturedPlaneCoordinate_surjective

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- On complex points, the maps induced by the two Seidel fibre inclusions `Y → E_k(Y)` at
`[1,0]` and `[0,1]` are injective and have disjoint ranges. -/
@[blueprint "HodgeAtoms.seidelDisjointFibreMaps"]
theorem seidelDisjointFibreMaps {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y) :
    ∃ f₀ fI : Y.over ⟶ E.variety.over,
      (∀ y : ComplexPoint Y.over,
        Point.map f₀ y = E.points (seidelFibreZero k (ComplexPoint Y.over) y)) ∧
      (∀ y : ComplexPoint Y.over,
        Point.map fI y = E.points (seidelFibreInfinity k (ComplexPoint Y.over) y)) ∧
      Function.Injective (Point.map f₀) ∧
      Function.Injective (Point.map fI) ∧
      Disjoint (Set.range (Point.map f₀)) (Set.range (Point.map fI)) := by
  obtain ⟨u₀, hu₀⟩ := puncturedPlaneCoordinate_surjective seidelZeroVector
  obtain ⟨uI, huI⟩ := puncturedPlaneCoordinate_surjective seidelInfinityVector
  obtain ⟨f₀, hf₀⟩ :=
    seidelFibreInclusions (k := k) (Y := Y) E seidelZeroVector u₀ hu₀
  obtain ⟨fI, hfI⟩ :=
    seidelFibreInclusions (k := k) (Y := Y) E seidelInfinityVector uI huI
  have hf₀' : ∀ y : ComplexPoint Y.over,
      Point.map f₀ y = E.points (seidelFibreZero k (ComplexPoint Y.over) y) := by
    intro y
    rw [seidelFibreZero_apply (k := k) (Y := ComplexPoint Y.over) y]
    exact hf₀ y
  have hfI' : ∀ y : ComplexPoint Y.over,
      Point.map fI y = E.points (seidelFibreInfinity k (ComplexPoint Y.over) y) := by
    intro y
    rw [seidelFibreInfinity_apply (k := k) (Y := ComplexPoint Y.over) y]
    exact hfI y
  refine ⟨f₀, fI, hf₀', hfI', ?_, ?_, ?_⟩
  · intro y y' h
    apply seidelFibreZero_injective k (ComplexPoint Y.over)
    apply E.points.injective
    rw [← hf₀' y, ← hf₀' y', h]
  · intro y y' h
    apply seidelFibreInfinity_injective k (ComplexPoint Y.over)
    apply E.points.injective
    rw [← hfI' y, ← hfI' y', h]
  · rw [Set.disjoint_left]
    intro z hz₀ hzI
    rcases hz₀ with ⟨y, rfl⟩
    rcases hzI with ⟨y', hy'⟩
    have h : E.points (seidelFibreZero k (ComplexPoint Y.over) y) =
        E.points (seidelFibreInfinity k (ComplexPoint Y.over) y') := by
      calc
        E.points (seidelFibreZero k (ComplexPoint Y.over) y)
            = Point.map f₀ y := (hf₀' y).symm
        _ = Point.map fI y' := hy'.symm
        _ = E.points (seidelFibreInfinity k (ComplexPoint Y.over) y') := hfI' y'
    exact seidelFibreZero_ne_seidelFibreInfinity k (ComplexPoint Y.over) y y'
      (E.points.injective h)

end HodgeAtoms
