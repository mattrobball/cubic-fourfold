module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Affine contraction of an ideal along the kernel of a closed subscheme

For an affine morphism `q : B ⟶ Q` and an ideal sheaf `I` on `B`, the kernel of
`I.subschemeι ≫ q` is the canonical contraction of `I` to `Q`. On each affine
open of `Q` that kernel is the ordinary ideal contraction of `I` on the preimage.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Let `q : B ⟶ Q` be an affine morphism and `I` an ideal sheaf on `B`. On each
affine open `U` of `Q`, the kernel ideal of `I.subschemeι ≫ q` is the contraction
of `I` on `q⁻¹U` along `q` on sections. -/
@[blueprint "canonical_contraction_affine_ideal"]
theorem canonicalContraction_affine_ideal
    {B Q : Scheme} (q : B ⟶ Q) [IsAffineHom q]
    (I : B.IdealSheafData) (U : Q.affineOpens) :
    ((I.subschemeι ≫ q).ker).ideal U =
      Ideal.comap (q.app U.1).hom
        (I.ideal ⟨q ⁻¹ᵁ U.1, U.2.preimage q⟩) := by
  rw [Scheme.Hom.ker_apply (I.subschemeι ≫ q) U]
  erw [Scheme.Hom.comp_app I.subschemeι q U.1]
  erw [CommRingCat.hom_comp]
  erw [← RingHom.comap_ker]
  erw [Scheme.IdealSheafData.ker_subschemeι_app I ⟨q ⁻¹ᵁ U.1, U.2.preimage q⟩]

end HodgeAtoms
