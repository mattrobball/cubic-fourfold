module

public import HodgeAtoms.Nodes.def.chow.extended_rees_algebra.saturation_flat
import all HodgeAtoms.Nodes.def.chow.extended_rees_algebra.saturation_flat

public section

open CategoryTheory AlgebraicGeometry
open Ideal.extendedReesAlgebra
open HodgeAtoms

namespace HodgeAtoms

universe u v

variable {R : Type u} [CommRing R] {k : Type v} [Field k] [Algebra k R]

/-- Value of `satLineHom` on a constant polynomial. -/
theorem satLineHom_C (J q : Ideal R) (a : k) :
    satLineHom J q (Polynomial.C a) =
      Ideal.Quotient.mk _ (algebraMap R _ (algebraMap k R a)) := by
  simp [satLineHom]

/-- Value of `satLineHom` on the indeterminate. -/
theorem satLineHom_X (J q : Ideal R) :
    satLineHom J q (Polynomial.X : Polynomial k) =
      Ideal.Quotient.mk _ (extendedReesAlgebra.param J) := by
  simp [satLineHom]

end HodgeAtoms
