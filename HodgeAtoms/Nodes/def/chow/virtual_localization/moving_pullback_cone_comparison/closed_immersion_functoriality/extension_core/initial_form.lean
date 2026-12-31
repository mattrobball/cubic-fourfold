module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- The symbol of an element divided by the Rees parameter is the degree one class of its numerator. -/
theorem coneSpecialization_initialForm {R : Type} [CommRing R]
    (I : Ideal R) (a : R) (ha : a ∈ I) (x : I.extendedReesAlgebra)
    (hx : tInv I * x = algebraMap R _ a) :
    toAssociatedGraded I x = Ideal.AssociatedGraded.mk I 1 ⟨a, by simpa using ha⟩ := by
  have h : a ∈ I ^ 1 := by simpa using ha
  refine Eq.trans (congrArg (toAssociatedGraded I) ?_)
    (toAssociatedGraded_C_mul_T_natCast I h)
  apply Subtype.ext
  have hh := congrArg Subtype.val hx
  rw [Subalgebra.coe_mul, coe_tInv, Subalgebra.coe_algebraMap, ← C_eq_algebraMap] at hh
  change (x : LaurentPolynomial R) = C a * T (1 : ℤ)
  apply (isUnit_T (-1 : ℤ)).mul_right_inj.mp
  rw [hh, mul_left_comm, ← T_add, neg_add_cancel, T_zero, mul_one]

end HodgeAtoms.Stack
