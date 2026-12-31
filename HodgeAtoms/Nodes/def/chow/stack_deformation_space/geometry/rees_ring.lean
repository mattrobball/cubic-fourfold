module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.ReesAlgebra.Extended
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.Defs
import Mathlib.Algebra.Polynomial.RingDivision

public section

open Polynomial Ideal.extendedReesAlgebra
open scoped LaurentPolynomial

namespace HodgeAtoms

universe u

/-- The extended Rees algebra of an ideal of an algebra over a field is flat over the polynomial
ring in the deformation parameter. -/
@[blueprint "rees_flat_over_parameter"]
theorem flat_extendedReesAlgebra_parameter {k R : Type u} [Field k] [CommRing R] (J : Ideal R)
    (f : k →+* R) (φ : k[X] →+* J.extendedReesAlgebra)
    (hC : ∀ a, φ (C a) = algebraMap R _ (f a)) (hX : φ X = tInv J) : φ.Flat := by
  let : Algebra k[X] J.extendedReesAlgebra := φ.toAlgebra
  change Module.Flat k[X] J.extendedReesAlgebra
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, Submodule.eq_bot_iff]
  intro e he
  obtain ⟨⟨p, hp⟩, hpe⟩ := (Submodule.mem_torsion_iff _).1 he
  have hp0 : p ≠ 0 := nonZeroDivisors.ne_zero hp
  have h1 : φ p * e = 0 := hpe
  have h2 : J.extendedReesAlgebra.val.toRingHom.comp φ =
      (LaurentPolynomial.invert (R := R)).toRingEquiv.toRingHom.comp
        (Polynomial.toLaurent.comp (mapRingHom f)) := by
    refine Polynomial.ringHom_ext (fun a => ?_) ?_
    · change ((φ (C a) : J.extendedReesAlgebra) : R[T;T⁻¹]) =
        LaurentPolynomial.invert (Polynomial.toLaurent ((C a).map f))
      rw [hC, Polynomial.map_C, Polynomial.toLaurent_C, LaurentPolynomial.invert_C]
      rfl
    · change ((φ X : J.extendedReesAlgebra) : R[T;T⁻¹]) =
        LaurentPolynomial.invert (Polynomial.toLaurent (X.map f))
      rw [hX, coe_tInv, Polynomial.map_X, Polynomial.toLaurent_X, LaurentPolynomial.invert_T]
  have h3 : Polynomial.toLaurent (p.map f) ∈ nonZeroDivisors R[T;T⁻¹] := by
    have h : p.map f ∈ nonZeroDivisors R[X] := by
      rcases subsingleton_or_nontrivial R with _ | _
      · exact mem_nonZeroDivisors_iff_right.2 fun _ _ => Subsingleton.elim _ _
      · refine Polynomial.mem_nonZeroDivisors_of_leadingCoeff ?_
        rw [Polynomial.leadingCoeff_map_of_injective f.injective]
        exact ((leadingCoeff_ne_zero.2 hp0).isUnit.map f).mem_nonZeroDivisors
    have := IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers (X : R[X])) R[T;T⁻¹] h
    simpa only [Submonoid.mem_comap, LaurentPolynomial.algebraMap_eq_toLaurent] using this
  have h4 : Polynomial.toLaurent (p.map f) *
      LaurentPolynomial.invert (e : R[T;T⁻¹]) = 0 := by
    have h := congrArg (fun z : J.extendedReesAlgebra =>
      LaurentPolynomial.invert (z : R[T;T⁻¹])) h1
    have h' : ((φ p : J.extendedReesAlgebra) : R[T;T⁻¹]) =
        LaurentPolynomial.invert (Polynomial.toLaurent (p.map f)) := DFunLike.congr_fun h2 p
    simpa only [MulMemClass.coe_mul, ZeroMemClass.coe_zero, map_mul, map_zero, h',
      LaurentPolynomial.involutive_invert _] using h
  have h5 : LaurentPolynomial.invert (e : R[T;T⁻¹]) = 0 :=
    (mul_left_mem_nonZeroDivisors_eq_zero_iff h3).1 h4
  exact Subtype.ext (LaurentPolynomial.invert.injective (h5.trans (map_zero _).symm))

end HodgeAtoms
