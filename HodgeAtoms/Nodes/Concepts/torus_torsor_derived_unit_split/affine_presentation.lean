module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Group.Affine
import StacksFrontier.AlgebraicGeometry.FormalSpace.SpectrumEssentiallySurjective

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped CategoryTheory.Obj

namespace HodgeAtoms.Stack

universe u

/-- The canonical affine presentation, regarded as an isomorphism over the base. -/
theorem affine_over_presentation {R : Type u} [CommRing R]
    (W : Over (Spec (CommRingCat.of R))) [IsAffine W.left] :
    let alg : Algebra R Γ(W.left, ⊤) :=
      (W.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom).toAlgebra
    ∃ i : W ≅ (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R Γ(W.left, ⊤))),
      i.hom.left = W.left.isoSpec.hom := by
  intro alg
  refine ⟨Over.isoMk W.left.isoSpec ?_, rfl⟩
  rw [algSpec_obj_hom]
  exact Stacks.AlgebraicGeometry.FormalSpace.isoSpec_hom_comp_Spec_map_ΓSpecIso_inv_appTop W.hom

end HodgeAtoms.Stack
