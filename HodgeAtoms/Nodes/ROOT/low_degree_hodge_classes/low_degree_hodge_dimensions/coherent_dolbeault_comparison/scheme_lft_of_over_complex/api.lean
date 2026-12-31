module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
import all HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The structure morphism of `X` viewed as a scheme locally of finite type over `ℂ` is
`X.hom` followed by `Spec` of the `ULift` identification. -/
theorem schemeLFTOfOverComplex_hom (X : Over (Spec (CommRingCat.of ℂ)))
    (hX : LocallyOfFiniteType X.hom) :
    (schemeLFTOfOverComplex X hX).obj.hom =
      X.hom ≫ Spec.map (CommRingCat.ofHom
        (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom) := by
  rfl

end HodgeAtoms
