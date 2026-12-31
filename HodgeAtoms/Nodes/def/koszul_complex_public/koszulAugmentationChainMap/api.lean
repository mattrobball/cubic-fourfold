module

public import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap
import all HodgeAtoms.Nodes.«def».koszul_complex_public.koszulAugmentationChainMap
public section

universe u v

open CategoryTheory

namespace HodgeAtoms

variable (A : Type u) [CommRing A]
variable (E : Type v) [AddCommGroup E] [Module A E]

/-- In degree zero, the Koszul augmentation chain map sends `x` to the ULift of the
degree-zero augmentation of `x`. -/
theorem koszulAugmentationChainMap_f_zero_down_apply (φ : Module.Dual A E)
    (x : ExteriorAlgebra.exteriorPower A 0 E) :
    ULift.down (((koszulAugmentationChainMap A E φ).f 0) x) =
      koszulDegreeZeroAugmentation A E (Ideal.span (Set.range φ)) x := by
  rfl

end HodgeAtoms
