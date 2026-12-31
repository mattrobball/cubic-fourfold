module

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv
import all HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The unfolding equation of `affineSpaceStack`: it is the stack of the scheme
`Spec R[X₀, …, Xₙ₋₁]` over `Spec R`. -/
theorem affineSpaceStack_eq (R : Type u) [CommRing R] (n : ℕ) :
    affineSpaceStack R n =
      ⟨schemeStack (Spec (CommRingCat.of (MvPolynomial (Fin n) R))),
        schemeStackMap (Spec.map (CommRingCat.ofHom
          (MvPolynomial.C : R →+* MvPolynomial (Fin n) R)))⟩ := by
  rfl

end HodgeAtoms.Stack
