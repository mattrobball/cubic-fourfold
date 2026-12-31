module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Scheme

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- An automorphism of an affine scheme whose map on top global sections is the identity
is the identity. -/
theorem affine_auto_eq_id_of_appTop {X : Scheme.{u}} [IsAffine X] (g : X ≅ X)
    (h : g.hom.appTop = 𝟙 _) : g.hom = 𝟙 X := by
  have h1 := Scheme.isoSpec_hom_naturality (X := X) (Y := X) g.hom
  rw [h, Spec.map_id, Category.comp_id] at h1
  have h2 := congrArg (fun f => f ≫ X.isoSpec.inv) h1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h2
  exact h2.symm

end HodgeAtoms
