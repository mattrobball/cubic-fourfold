module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.LinearAlgebra.HodgeStructure
public import Mathlib.LinearAlgebra.TensorProduct.Lift

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The library Hodge-class submodule agrees with the inverse image of its middle complex
piece under a rational linear coefficient map. -/
@[blueprint "pure_hodge_class_inverse_image"]
theorem pureHodgeClass_eq_inverseImage
    {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℂ W]
    [Module ℚ W] [IsScalarTower ℚ ℂ W] (p : ℕ) (j : V →ₗ[ℚ] W)
    (P : Submodule ℂ W) (H : HodgeStructure.Pure V (2 * p))
    (hPiece : H.piece p p = P.comap (j.liftBaseChange ℂ)) :
    HodgeStructure.Pure.hodgeClasses p H = (P.restrictScalars ℚ).comap j := by
  ext x
  simp [HodgeStructure.Pure.hodgeClasses, hPiece, HodgeStructure.ofBase,
    LinearMap.liftBaseChange_tmul]

end HodgeAtoms
