module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- The actual map `Y ⟶ E` sending a complex point `y` to the Seidel class of `(v, y)`,
for a Seidel vector `v` whose coordinates are those of a punctured-plane point `u`.
Both weights are covered at once: `u` is an arbitrary complex point of the punctured
plane, and the choice of `u` for the zero and the infinite end is left to a separate job. -/
@[blueprint "HodgeAtoms.seidelFibreInclusions"]
theorem seidelFibreInclusions {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (v : SeidelVector) (u : ComplexPoint puncturedPlane)
    (hv : ∀ i, v.val i = puncturedPlaneCoordinate u i) :
    ∃ f : Y.over ⟶ E.variety.over, ∀ y : ComplexPoint Y.over,
      Point.map f y = E.points (seidelMk k v y) := by
  refine ⟨lift (toUnit Y.over ≫ u) (𝟙 Y.over) ≫ E.quotient, fun y => ?_⟩
  have hlift : y ≫ lift (toUnit Y.over ≫ u) (𝟙 Y.over) = lift u y := by
    rw [comp_lift]
    congr 1
    · rw [← Category.assoc]
      have hyunit : y ≫ toUnit Y.over = 𝟙 (𝟙_ (Over Sℂ)) := by
        simpa using (SemiCartesianMonoidalCategory.toUnit_unique (y ≫ toUnit Y.over)
          (𝟙 (𝟙_ (Over Sℂ))))
      rw [hyunit]
      rfl
  change y ≫ (lift (toUnit Y.over ≫ u) (𝟙 Y.over) ≫ E.quotient) = _
  rw [← Category.assoc, hlift]
  exact E.quotient_points u y v hv

end HodgeAtoms

