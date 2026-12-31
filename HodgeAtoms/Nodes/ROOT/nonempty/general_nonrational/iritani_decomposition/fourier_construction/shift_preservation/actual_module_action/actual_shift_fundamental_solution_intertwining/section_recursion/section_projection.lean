module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.SeidelVariety
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The map given on complex points by the constant Seidel section is a section
of the algebraic projection. -/
theorem seidelSectionProjection {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] (E : SeidelVariety k Y)
    (π : E.variety.over ⟶ P₁)
    (hπ : ∀ z : ComplexPoint E.variety.over,
      Point.map π z = projectivizationToComplexPoint (n := 1)
        (seidelProjection k (ComplexPoint Y.over) (E.points.symm z)))
    (x : ComplexPoint Y.over) (c : P₁ ⟶ E.variety.over)
    (hc : ∀ v : SeidelVector, Point.map c (vectorToComplexPoint (n := 1) v.val v.property) =
      E.points (seidelMk k v x)) :
    c.left ≫ π.left = 𝟙 _ := by
  have : SmoothOfRelativeDimension 1 (P₁).hom := projective_space_smooth_relative_dimension 1
  have : Smooth (P₁).hom := SmoothOfRelativeDimension.smooth (n := 1) (f := (P₁).hom)
  have : IsReduced (P₁).left := Scheme.Hom.isReduced_of_smooth (P₁).hom
  have : IsProper (P₁).hom := ProjectiveSpace.toBaseProper (Fin 2) S
  have eq : c ≫ π = 𝟙 P₁ := by
    apply Stacks.Varieties.overHom_ext_of_points
    intro p
    obtain ⟨w,rfl⟩ := surjective_vectorToComplexPoint p
    let v : SeidelVector := w
    change Point.map (c ≫ π) (vectorToComplexPoint (n := 1) v.val v.property) =
      Point.map (𝟙 P₁) (vectorToComplexPoint (n := 1) v.val v.property)
    rw [Point.map_comp_apply, hc v, hπ, E.points.symm_apply_apply, seidelProjection_mk,
      AlgebraicGeometry.Point.map_id]
    rfl
  exact congrArg (fun f : P₁ ⟶ P₁ => f.left) eq

end HodgeAtoms
