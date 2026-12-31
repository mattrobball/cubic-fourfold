module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Category.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- An automorphism of a scheme which is the identity on every member of an affine open
cover is the identity. -/
theorem scheme_auto_eq_id_of_affineOpens {T : Scheme.{u}} (g : T ≅ T)
    (h : ∀ (U : Scheme.{u}) [IsAffine U] (j : U ⟶ T) [IsOpenImmersion j],
      j ≫ g.hom = j) :
    g.hom = 𝟙 T := by
  apply Scheme.Cover.hom_ext T.affineCover g.hom (𝟙 T)
  intro x
  rw [Category.comp_id]
  exact h _ _

end HodgeAtoms
