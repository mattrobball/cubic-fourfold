module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.initial_form

public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- Under a coefficient map an element dividing an original constant by the inner parameter becomes the constant given by the corresponding divided inner element. -/
theorem coneSpecialization_doubleDivision {R : Type} [CommRing R]
    (I : Ideal R) (J : Ideal I.extendedReesAlgebra)
    {G : Type} [CommRing G] (A : Ideal G)
    (π : I.extendedReesAlgebra →+* G)
    (φ : J.extendedReesAlgebra →+* A.extendedReesAlgebra)
    (hc : ∀ a, φ (algebraMap I.extendedReesAlgebra _ a) =
      algebraMap G A.extendedReesAlgebra (π a))
    (a : R) (ha : a ∈ I) (x : J.extendedReesAlgebra)
    (h : algebraMap I.extendedReesAlgebra _ (tInv I) * x =
      algebraMap I.extendedReesAlgebra _ (algebraMap R _ a)) :
    ∃ y, tInv I * y = algebraMap R _ a ∧ φ x = algebraMap G A.extendedReesAlgebra (π y) := by
  let y : I.extendedReesAlgebra :=
    ⟨C a * T 1, Ideal.C_mul_T_mem_extendedReesAlgebra_iff.mpr (by simpa using ha)⟩
  have hy : tInv I * y = algebraMap R _ a := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, coe_tInv, Subalgebra.coe_algebraMap, ← C_eq_algebraMap]
    change T (-1) * (C a * T 1) = C a
    rw [mul_left_comm, ← T_add, neg_add_cancel, T_zero, mul_one]
  have he : x = algebraMap I.extendedReesAlgebra J.extendedReesAlgebra y := by
    rw [← hy, map_mul] at h
    have hh := congrArg Subtype.val h
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
      ← C_eq_algebraMap] at hh
    apply Subtype.ext
    ext n : 1
    have inj : Function.Injective (fun z : I.extendedReesAlgebra => tInv I * z) := by
      intro a b hab
      have heq := congrArg Subtype.val hab
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, coe_tInv] at heq
      exact Subtype.ext ((isUnit_T (-1 : ℤ)).mul_right_inj.mp heq)
    apply inj
    simpa using congrArg (fun z : LaurentPolynomial I.extendedReesAlgebra => z.coeff n) hh
  exact ⟨y, hy, (congrArg φ he).trans (hc y)⟩

end HodgeAtoms.Stack
