module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.KoszulComplex.Basic
public import Mathlib.RingTheory.Regular.RegularSequence


public section

universe u v

open CategoryTheory

namespace HodgeAtoms

variable (A : Type u) [CommRing A]
variable (E : Type v) [AddCommGroup E] [Module A E]

-- Retired nodes (ledger RETIRE, user "No delete. Retire.", Nov 11 2026): kept unused; users use the Tau Ceti declarations.





/-- The degree-zero augmentation to the quotient by an ideal. -/
@[blueprint "def.koszul_complex.degree_zero_augmentation"]
def koszulDegreeZeroAugmentation (I : Ideal A) :
    ExteriorAlgebra.exteriorPower A 0 E →ₗ[A] A ⧸ I :=
  ((Ideal.Quotient.mkₐ A I).toLinearMap).comp
    (ExteriorAlgebra.algebraMapInv.toLinearMap.comp (Submodule.subtype _))








end HodgeAtoms
