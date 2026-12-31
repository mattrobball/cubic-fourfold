module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_rees
public import HodgeAtoms.Nodes.«def».chow.deformation_space.affine_chart
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section
open CategoryTheory AlgebraicGeometry Ideal.extendedReesAlgebra LaurentPolynomial
namespace HodgeAtoms.Stack

/-- A subring of an extended Rees algebra containing constants, the parameter and the divided elements for a generating set contains every element. -/
theorem coneSpecialization_reesSpan {R : Type} [CommRing R]
    (I : Ideal R) (G : Set R) (e : I = Ideal.span G)
    (U : Subring I.extendedReesAlgebra)
    (hc : ∀ a, algebraMap R I.extendedReesAlgebra a ∈ U) (ht : tInv I ∈ U)
    (h : ∀ a ∈ G, ∃ y ∈ U, tInv I * y = algebraMap R I.extendedReesAlgebra a) :
    ∀ x, x ∈ U := by
  subst I
  let I := Ideal.span G
  let V := U.map I.extendedReesAlgebra.val.toRingHom
  have gen (a : R) (ha : a ∈ G) : C a * T 1 ∈ V := by
    obtain ⟨y, hy, ey⟩ := h a ha
    refine ⟨y, hy, ?_⟩
    have hh := congrArg Subtype.val ey
    rw [Subalgebra.coe_mul, coe_tInv, Subalgebra.coe_algebraMap, ← C_eq_algebraMap] at hh
    apply (isUnit_T (-1 : ℤ)).mul_right_inj.mp
    change T (-1) * (y : LaurentPolynomial R) = _
    rw [hh, mul_left_comm, ← T_add, neg_add_cancel, T_zero, mul_one]
  intro x
  have hx : (x : LaurentPolynomial R) ∈ V :=
    rees_mem_of_generators G (RingHom.id _) V
      (fun a => ⟨algebraMap R I.extendedReesAlgebra a, hc a, by
        change ((algebraMap R I.extendedReesAlgebra a : I.extendedReesAlgebra) :
          LaurentPolynomial R) = C a
        rw [Subalgebra.coe_algebraMap, ← C_eq_algebraMap]⟩)
      ⟨tInv I, ht, coe_tInv I⟩ gen x.property
  obtain ⟨y, hy, ey⟩ := hx
  exact (show y = x from Subtype.ext ey) ▸ hy

end HodgeAtoms.Stack
