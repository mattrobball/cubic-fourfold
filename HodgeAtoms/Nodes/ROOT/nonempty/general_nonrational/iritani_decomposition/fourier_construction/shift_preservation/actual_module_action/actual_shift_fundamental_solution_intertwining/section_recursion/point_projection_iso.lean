module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.reduced_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.curve_vertical_proj_inj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

set_option cleanup.letToHave false
attribute [local instance] pointVarietyAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The projection of a Seidel variety of the point to the projective line is an isomorphism. -/
theorem seidelPoint_projection_isIso (k : ℤ) (E₀ : SeidelVariety k pointVariety) :
    ∃ d : E₀.variety.over ⟶ P₁, IsIso d ∧
      ∀ (v : SeidelVector) (y : ComplexPoint pointVariety.over),
        Point.map d (E₀.points (seidelMk k v y)) =
          projectivizationToComplexPoint (n := 1) (Projectivization.mk' ℂ v) := by
  obtain ⟨d, hd⟩ := seidelAlgebraicProjection E₀
  have hsub := pointVariety_complexPoint_subsingleton
  have hval : ∀ (v : SeidelVector) (y : ComplexPoint pointVariety.over),
      Point.map d (E₀.points (seidelMk k v y)) =
        projectivizationToComplexPoint (n := 1) (Projectivization.mk' ℂ v) := by
    intro v y
    rw [hd, E₀.points.symm_apply_apply, seidelProjection_mk]
  refine ⟨d, ?_, hval⟩
  have hsrc : IsIntegral E₀.variety.over.left := E₀.variety.isIntegral
  have htrg : IsIntegral (P₁).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  have hrel : SmoothOfRelativeDimension 1 (P₁).hom := projective_space_smooth_relative_dimension 1
  have hsm : Smooth (P₁).hom := SmoothOfRelativeDimension.smooth 1 (P₁).hom
  have hproj : IsProjective E₀.variety.over.hom := E₀.variety.projective
  have hproper : IsProper d.left := by
    have hd' : IsProper (d.left ≫ (P₁).hom) := by
      rw [Over.w]
      infer_instance
    have hs : IsProper (P₁).hom := inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
    exact IsProper.of_comp d.left (P₁).hom
  have hrep : ∀ x : ComplexPoint E₀.variety.over, ∃ v : SeidelVector,
      x = E₀.points (seidelMk k v pointVarietyPoint) := by
    intro x
    obtain ⟨z, rfl⟩ := E₀.points.surjective x
    obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep z
    have hy : y = pointVarietyPoint := Subsingleton.elim _ _
    subst y
    exact ⟨v, rfl⟩
  have hi : IsIso d.left := by
    refine isIsoOfProperBijectiveComplexPoints d ⟨?_, ?_⟩
    · intro x y h
      obtain ⟨v, rfl⟩ := hrep x
      obtain ⟨w, rfl⟩ := hrep y
      rw [hval, hval] at h
      obtain ⟨s, hs⟩ := (Projectivization.mk'_eq_mk'_iff ℂ v w).mp
        (seidelProjectivizationToComplexPoint_injective h)
      exact congrArg E₀.points ((seidelMk_eq_seidelMk_iff k _).mpr
        ⟨s, Subtype.ext (congrArg Subtype.val hs), Subsingleton.elim _ _⟩)
    · intro w
      obtain ⟨p, rfl⟩ := surjective_projectivizationToComplexPoint (n := 1) w
      induction p using Projectivization.ind with
      | h v hv => exact ⟨E₀.points (seidelMk k ⟨v, hv⟩ pointVarietyPoint), hval ⟨v, hv⟩ _⟩
  exact Over.isIso_of_isIso_left d

end HodgeAtoms
