module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.fibre_inclusions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.puncturedPlaneCoordinate_surjective

import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
import Mathlib.Analysis.Complex.Polynomial.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms


variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]

/-- The inclusions indexed by nonzero vectors satisfy the transition
equation as scheme maps, hence also after base change to dual numbers. -/
theorem seidelFibreTranslation (E : SeidelVariety k Y) :
    ∃ f : SeidelVector → (Y.over ⟶ E.variety.over),
      (∀ v (y : ComplexPoint Y.over), Point.map (f v) y = E.points (seidelMk k v y)) ∧
      ∀ (v : SeidelVector) (s : ℂˣ) (t : Y.over ⟶ Y.over),
        (∀ y : ComplexPoint Y.over, Point.map t y = (s ^ k : ℂˣ) • y) →
        t ≫ f (s • v) = f v := by
  have h (v : SeidelVector) : ∃ f : Y.over ⟶ E.variety.over,
      ∀ y : ComplexPoint Y.over, Point.map f y = E.points (seidelMk k v y) := by
    obtain ⟨u, hu⟩ := puncturedPlaneCoordinate_surjective v
    exact seidelFibreInclusions E v u hu
  choose f hf using h
  refine ⟨f, hf, fun v s t ht => ?_⟩
  have : IsReduced Y.over.left := inferInstanceAs (IsReduced Y.scheme)
  apply Stacks.Varieties.overHom_ext_of_points
  intro y
  rw [← Category.assoc]
  exact (hf _ (y ≫ t)).trans ((congrArg (fun a => E.points (seidelMk k (s • v) a)) (ht y)).trans
    ((congrArg E.points (seidelMk_smul (Y := ComplexPoint Y.over) k s v y)).trans (hf v y).symm))

/-- A prescribed marked value on a smooth variety factors through
the actual inclusion of the specified fibre. -/
theorem SeidelVariety.fibreFactorization (E : SeidelVariety k Y)
    (v : SeidelVector) (f : Y.over ⟶ E.variety.over)
    (hf : ∀ y : ComplexPoint Y.over, Point.map f y = E.points (seidelMk k v y))
    {F : SmoothProjectiveComplexVariety} (m : F.over ⟶ Y.over)
    (i : F.over ⟶ E.variety.over)
    (hi : ∀ x : ComplexPoint F.over, Point.map i x = E.points (seidelMk k v (x ≫ m))) :
    i = m ≫ f := by
  have : IsReduced F.over.left := inferInstanceAs (IsReduced F.scheme)
  apply Stacks.Varieties.overHom_ext_of_points
  intro x
  rw [← Category.assoc]
  exact (hi x).trans (hf (x ≫ m)).symm

end HodgeAtoms
