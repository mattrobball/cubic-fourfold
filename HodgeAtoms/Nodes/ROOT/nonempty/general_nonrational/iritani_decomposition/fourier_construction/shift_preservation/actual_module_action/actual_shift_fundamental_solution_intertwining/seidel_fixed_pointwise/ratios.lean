module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint AlgebraicGeometry.ComplexProjectiveSpace
open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry

namespace HodgeAtoms

open SeidelVarietyHelpers

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- Normalize a pair of regular functions by a unit coordinate and
evaluate the resulting morphism in homogeneous coordinates. -/
theorem projectiveLineRatios (Z : Over S) (d : Fin 2 → Γ(Z.left, ⊤))
    (i : Fin 2) (hu : IsUnit (d i)) :
    ∃ r : Z ⟶ P₁, ∀ (x : ComplexPoint Z) (v : Fin 2 → ℂ) (hv : v ≠ 0),
      (∀ j, ptEval x (d j) = v j) →
      x ≫ r = vectorToComplexPoint (n := 1) v hv := by
  let a : Fin 2 → Γ(Z.left, ⊤) := fun j => (↑hu.unit⁻¹ : Γ(Z.left, ⊤)) * d j
  let m : Z ⟶ Over.mk (complexAffineSpace (Fin 2) ↘ S) :=
    Over.homMk (AffineSpace.homOfVector Z.hom a) (AffineSpace.homOfVector_over _ _)
  let c : Over.mk (complexAffineSpace (Fin 2) ↘ S) ⟶ P₁ :=
    Over.homMk (chartAffineToProjectiveSpace (n := 1) i)
      (chartAffineToProjectiveSpace_over i)
  refine ⟨m ≫ c, ?_⟩
  intro x v hv h
  have hi : v i ≠ 0 := (h i) ▸ (hu.map (ptEval x)).ne_zero
  let w : {v : CoordinateSpace 1 // v i ≠ 0} := ⟨v, hi⟩
  have hm : x ≫ m = vectorChartToAffinePoint i w := by
    apply (affineSpaceEquiv (Fin 2)).injective
    change _ = (affineSpaceEquiv (Fin 2)) ((affineSpaceEquiv (Fin 2)).symm _)
    rw [Equiv.apply_symm_apply]
    funext j
    have heval : affineSpaceEquiv (Fin 2) (x ≫ m) j =
        ptEval (x ≫ m) (AffineSpace.coord S j) := (ptEval_apply _ _).symm
    rw [heval]
    change _ = (v i)⁻¹ * v j
    have hj : m.left.appTop (AffineSpace.coord S j) = a j :=
      AffineSpace.homOfVector_appTop_coord _ _ j
    rw [ptEval_comp, hj]
    dsimp only [a]
    rw [map_mul, map_units_inv, hu.unit_spec, h, h]
  rw [← Category.assoc, hm]
  exact chartVectorToComplexPoint_eq i w

end HodgeAtoms
