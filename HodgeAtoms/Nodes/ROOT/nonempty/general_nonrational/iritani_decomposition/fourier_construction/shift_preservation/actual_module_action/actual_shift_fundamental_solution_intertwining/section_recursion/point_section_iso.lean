module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety

import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.reduced_graph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild4_public.projectiveSpace_fin_isIntegral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety.api
import TauCeti.CategoryTheory.Comma.Over

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

set_option cleanup.letToHave false
attribute [local instance] pointVarietyAction
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The Seidel variety of the point is the projective line: the section `[v] ↦ [v, point]` is an
isomorphism. -/
@[blueprint "HodgeAtoms.seidelPoint_section_isIso"]
theorem seidelPoint_section_isIso (k : ℤ)
    (E₀ : SeidelVariety k pointVariety) (c : P₁ ⟶ E₀.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
        E₀.points (seidelMk k v pointVarietyPoint)) : IsIso c := by
  have hsrc : IsIntegral (P₁).left := TwistInvariance.projectiveSpace_fin_isIntegral ℂ 1
  have htrg : IsIntegral E₀.variety.over.left := E₀.variety.isIntegral
  have hsm : Smooth E₀.variety.over.hom := E₀.variety.smooth
  have hproj : IsProjective E₀.variety.over.hom := E₀.variety.projective
  have hproper : IsProper c.left := by
    have hc' : IsProper (c.left ≫ E₀.variety.over.hom) := by
      rw [Over.w]
      exact inferInstanceAs (IsProper (ProjectiveSpace.toBase (Fin 2) S))
    exact IsProper.of_comp c.left E₀.variety.over.hom
  have hi : IsIso c.left := by
    refine isIsoOfProperBijectiveComplexPoints c ⟨?_, ?_⟩
    · intro x y h
      obtain ⟨v, rfl⟩ := surjective_vectorToComplexPoint (n := 1) x
      obtain ⟨w, rfl⟩ := surjective_vectorToComplexPoint (n := 1) y
      have he := E₀.points.injective (((hc v).symm.trans h).trans (hc w))
      obtain ⟨a, ha, -⟩ := (seidelMk_eq_seidelMk_iff k _).mp he
      have hv : v = (a • (w : SeidelVector) : SeidelVector) := ha.symm
      subst v
      exact vectorToComplexPoint_smul (n := 1) w.val w.property a.val a.ne_zero
    · intro x
      obtain ⟨z,rfl⟩ := E₀.points.surjective x
      obtain ⟨⟨v,y⟩,rfl⟩ := Quotient.exists_rep z
      have hy : y = pointVarietyPoint := @Subsingleton.elim _ pointVariety_complexPoint_subsingleton _ _
      subst y
      exact ⟨_,hc v⟩
  exact Over.isIso_of_isIso_left c

end HodgeAtoms
