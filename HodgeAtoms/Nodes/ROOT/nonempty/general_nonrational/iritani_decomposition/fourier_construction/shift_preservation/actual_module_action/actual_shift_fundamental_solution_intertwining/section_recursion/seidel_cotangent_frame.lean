module
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.cotangent_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.seidel_point_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_section_iso
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
import Mathlib.Analysis.Complex.Polynomial.Basic

public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SemiCartesianMonoidalCategory AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance] pointVarietyAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "P" => puncturedPlane

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [MulAction ℂˣ (ComplexPoint Y.over)]

/-- Pull the section and the fibre projections back to the plane of nonzero vectors. -/
theorem seidelPlaneSectionComparison (E : SeidelVariety k Y) (E₀ : SeidelVariety k pointVariety)
    (f : E.variety.over ⟶ E₀.variety.over)
    (hf : ∀ v y, Point.map f (E.points (seidelMk k v y)) =
        E₀.points (seidelMk k v pointVarietyPoint))
    (p : ComplexPoint Y.over) (c : P₁ ⟶ E.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E.points (seidelMk k v p)) :
    ∃ (π : P ⟶ P₁) (r : P ⟶ E₀.variety.over),
      (∀ u : ComplexPoint P, u ≫ π = vectorToComplexPoint (n := 1)
        (puncturedPlaneVector u).val (puncturedPlaneVector u).property) ∧
      IsPullback E.quotient.left (fst P Y.over).left f.left r.left ∧
      lift (𝟙 P) (toUnit P ≫ p) ≫ E.quotient = π ≫ c := by
  have hc₀ : ∀ v : SeidelVector,
      Point.map (c ≫ f) (vectorToComplexPoint (n := 1) v.val v.property) =
        E₀.points (seidelMk k v pointVarietyPoint) := by
    intro v
    rw [Point.map_comp_apply, hc v]
    exact hf v _
  have := seidelPoint_section_isIso k E₀ (c ≫ f) hc₀
  obtain ⟨r, hrs, -, hr⟩ := E₀.exists_planeProjection
  let π := r ≫ inv (c ≫ f)
  have hπ (u : ComplexPoint P) : u ≫ π = vectorToComplexPoint (n := 1)
      (puncturedPlaneVector u).val (puncturedPlaneVector u).property := by
    apply (cancel_mono (c ≫ f)).mp
    rw [Category.assoc, show π ≫ c ≫ f = r by simp [π], hr]
    exact (hc₀ _).symm
  refine ⟨π, r, hπ, E.isPullback_planeProjection E₀ r hr f ?_, ?_⟩
  · have : Smooth E.quotient.left := E.smooth
    have : Smooth E.variety.over.hom := E.variety.smooth
    have : Smooth (P ⊗ Y.over).hom := by rw [← E.quotient.w]; infer_instance
    have : IsReduced (P ⊗ Y.over).left := Scheme.Hom.isReduced_of_smooth (P ⊗ Y.over).hom
    apply Stacks.Varieties.overHom_ext_of_points
    intro x
    obtain ⟨u, y, rfl⟩ := exists_eq_lift_puncturedPlane x
    rw [← Category.assoc, ← Category.assoc, E.lift_quotient, lift_fst, hr]
    exact hf _ _
  · have := puncturedPlane_isIntegral
    have : Smooth E₀.variety.over.hom := E₀.variety.smooth
    have : Smooth (P).hom := by rw [← r.w]; infer_instance
    apply Stacks.Varieties.overHom_ext_of_points
    intro u
    have hu : u ≫ toUnit P = 𝟙 _ := toUnit_unique _ _
    rw [← Category.assoc, ← Category.assoc, comp_lift, Category.comp_id,
      ← Category.assoc u, hu, Category.id_comp, E.lift_quotient, hπ]
    exact (hc _).symm

end HodgeAtoms
