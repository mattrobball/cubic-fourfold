module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import StacksFrontier.Algebra.Polynomial.LaurentRingHomExt

public section

open LaurentPolynomial

namespace HodgeAtoms

universe u

/-- A Laurent polynomial constant on all field-valued points differs from
the specified constant by a nilpotent, even over a nonreduced base. -/
theorem isNilpotent_laurent_of_field_evaluations {R : Type u} [CommRing R]
    (p : LaurentPolynomial R) (a : R)
    (h : ∀ (K : Type u) [Field K] (f : R →+* K) (t : Kˣ), eval₂ f t p = f a) :
    IsNilpotent (p - C a) := by
  rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
  intro I hI
  have : I.IsPrime := hI
  let φ := algebraMap (LaurentPolynomial R) I.ResidueField
  let t := ((isUnit_T (R := R) 1).map φ).unit
  have he : eval₂ (φ.comp C) t = φ := by
    apply Stacks.LaurentPolynomial.ringHom_ext_of_T
    · intro r
      rw [eval₂_C]
      rfl
    · rw [eval₂_T, zpow_one]
      exact ((isUnit_T (R := R) 1).map φ).unit_spec
  have hp := h I.ResidueField (φ.comp C) t
  rw [he, RingHom.comp_apply] at hp
  rw [← Ideal.ker_algebraMap_residueField I]
  change φ (p - C a) = 0
  rw [map_sub, hp, sub_self]

end HodgeAtoms
