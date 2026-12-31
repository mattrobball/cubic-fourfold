module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- An extended Rees map given by coefficient change restricts to that map on the constant rings. -/
theorem coneSpecialization_reesConstant {R S : Type} [CommRing R] [CommRing S]
    (I : Ideal R) (J : Ideal S) (π : R →+* S)
    (φ : I.extendedReesAlgebra →+* J.extendedReesAlgebra)
    (h : ∀ x, (φ x : LaurentPolynomial S) =
      AddMonoidAlgebra.mapRingHom ℤ π (x : LaurentPolynomial R)) (a : R) :
    φ (algebraMap R _ a) = algebraMap S _ (π a) := by
  apply Subtype.ext
  rw [h, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap,
    ← C_eq_algebraMap, ← C_eq_algebraMap]
  exact AddMonoidAlgebra.mapRingHom_single π (0 : ℤ) a

end HodgeAtoms.Stack
