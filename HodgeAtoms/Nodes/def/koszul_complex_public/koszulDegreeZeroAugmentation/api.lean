module

public import HodgeAtoms.Nodes.«def».koszul_complex_public.koszulDegreeZeroAugmentation
import all HodgeAtoms.Nodes.«def».koszul_complex_public.koszulDegreeZeroAugmentation
public section

universe u v

open CategoryTheory

namespace HodgeAtoms

variable (A : Type u) [CommRing A]
variable (E : Type v) [AddCommGroup E] [Module A E]

theorem koszulDegreeZeroAugmentation_def (I : Ideal A) :
    koszulDegreeZeroAugmentation A E I =
      ((Ideal.Quotient.mkₐ A I).toLinearMap).comp
        (ExteriorAlgebra.algebraMapInv.toLinearMap.comp (Submodule.subtype _)) := by
  rfl

end HodgeAtoms
