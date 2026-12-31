module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.AffineSpace

import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.affine
public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A point map given by coordinate powers into an affine open is algebraic. -/
theorem positivePowerSection {ι κ : Type} {U V : Over S}
    [LocallyOfFiniteType U.hom]
    (ε : V ⟶ Over.mk (AffineSpace ι S ↘ S)) [IsOpenImmersion ε.left]
    (ε₁ : U ⟶ Over.mk (AffineSpace κ S ↘ S)) (σ : ι → κ) (w : ι → ℕ)
    (f : ComplexPoint U → ComplexPoint V)
    (h : ∀ (u : ComplexPoint U) (j : ι),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((f u ≫ ε).left.appTop (AffineSpace.coord S j)) =
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((u ≫ ε₁).left.appTop (AffineSpace.coord S (σ j)))) ^ w j) :
    ∃ F : U ⟶ V, ∀ u : ComplexPoint U, u ≫ F = f u := by
  apply exists_map_of_affine_coordinates ε f
    (fun j => (ε₁.left.appTop (AffineSpace.coord S (σ j))) ^ w j)
  intro u j
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).injective
  rw [h, Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, map_pow, map_pow]

end HodgeAtoms
