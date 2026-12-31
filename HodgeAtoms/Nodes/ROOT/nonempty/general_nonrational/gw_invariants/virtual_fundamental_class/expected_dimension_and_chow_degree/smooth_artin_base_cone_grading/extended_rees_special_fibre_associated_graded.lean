module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.extended_rees_algebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.associated_graded_rees_bridge

public section

namespace HodgeAtoms

open LaurentPolynomial
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
  (associatedGraded_reesQuotient_bridge reesShiftIdeal)

/-- Killing the deformation parameter in the extended Rees algebra gives the associated
graded ring, via the map taking degree-`n` monomials to terms of exponent `-n`. -/
@[blueprint "extended_rees_special_fibre_associated_graded"]
theorem extendedReesAlgebra.specialFibre_associatedGraded {R : Type*} [CommRing R]
    (J : Ideal R) (t : extendedReesAlgebra J) (ht : (t : LaurentPolynomial R) = T 1) :
    ∃ e : J.AssociatedGraded ≃+* (extendedReesAlgebra J ⧸ Ideal.span {t}),
      ∀ (n : ℕ) (x : ↥(J ^ n)) (y : extendedReesAlgebra J),
        (y : LaurentPolynomial R) = C (x : R) * T (-(n : ℤ)) →
        e (Ideal.AssociatedGraded.mk J n x) = Ideal.Quotient.mk _ y := by
  let A := extendedReesAlgebra J
  let I : Ideal A := Ideal.span {t}
  let toNegative : Polynomial R →ₐ[R] LaurentPolynomial R :=
    invert.toAlgHom.comp Polynomial.toLaurentAlg
  have hmonomial (m : ℤ) (r : R) (hr : r ∈ J ^ (-m).toNat) :
      C r * T m ∈ A := by
    rw [← single_eq_C_mul_T]
    intro i
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst i
      exact hr
    · exact Ideal.zero_mem _
  have himage (n : ℕ) (r : R) :
      toNegative (Polynomial.monomial n r) = C r * T (-(n : ℤ)) := by
    change invert (Polynomial.monomial n r).toLaurent = _
    rw [Polynomial.toLaurent_C_mul_T, map_mul, invert_C, invert_T]
  have hmem (f : reesAlgebra J) : toNegative f.1 ∈ A := by
    have hf (n : ℕ) : f.1.coeff n ∈ J ^ n := (mem_reesAlgebra_iff J _).mp f.2 n
    rw [f.1.as_sum_support, map_sum]
    refine sum_mem fun n _ => ?_
    rw [himage]
    exact hmonomial _ _ (by simpa using hf n)
  let lift : reesAlgebra J →+* A :=
    (toNegative.toRingHom.comp (reesAlgebra J).val.toRingHom).codRestrict A.toSubsemiring hmem
  let q : reesAlgebra J →+* (A ⧸ I) := (Ideal.Quotient.mk I).comp lift
  have hcoeff (f : reesAlgebra J) (n : ℕ) :
      (lift f : LaurentPolynomial R).coeff (-(n : ℤ)) = f.1.coeff n := by
    change (invert f.1.toLaurent).coeff _ = _
    rw [invert_apply, neg_neg, coeff_toLaurent]
    exact Finsupp.mapDomain_apply_of_injective Nat.castEmbedding.injective
      (AddMonoidAlgebra.coeff f.1) n
  have hshift (f : LaurentPolynomial R) (m k : ℤ) :
      (f * T k).coeff m = f.coeff (m - k) := by
    nth_rw 1 [show m = (m - k) + k by omega]
    rw [T, AddMonoidAlgebra.coeff_mul_single_add, mul_one]
  have hker : RingHom.ker q = reesShiftIdeal J := by
    ext f
    change Ideal.Quotient.mk I (lift f) = 0 ↔ f ∈ J.map (algebraMap R (reesAlgebra J))
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton',
      mem_map_algebraMap_reesAlgebra_iff]
    constructor
    · rintro ⟨a, ha⟩ n
      have hc := congrArg (fun z : A => (z : LaurentPolynomial R).coeff (-(n : ℤ))) ha
      change ((a : LaurentPolynomial R) * (t : LaurentPolynomial R)).coeff _ =
        (lift f : LaurentPolynomial R).coeff _ at hc
      rw [ht, hshift, hcoeff] at hc
      rw [← hc]
      have hindex : (-(-(n : ℤ) - 1)).toNat = n + 1 := by omega
      rw [← hindex]
      exact a.2 _
    · intro hf
      have ha : (lift f : LaurentPolynomial R) * T (-1) ∈ A := by
        intro m
        rw [hshift]
        by_cases hm : m + 1 ≤ 0
        · have hindex : m - (-1) = -(((-m - 1).toNat : ℕ) : ℤ) := by omega
          rw [hindex, hcoeff]
          convert hf (-m - 1).toNat using 2
          omega
        · have hindex : (-m).toNat = 0 := by omega
          simp [hindex]
      refine ⟨⟨(lift f : LaurentPolynomial R) * T (-1), ha⟩, Subtype.ext ?_⟩
      change (lift f : LaurentPolynomial R) * T (-1) * (t : LaurentPolynomial R) = _
      rw [ht, mul_T_assoc]
      simp
  have hsurj : Function.Surjective q := by
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    let term (m : ℤ) : A :=
      ⟨C (a.1.coeff m) * T m, hmonomial m _ (a.2 m)⟩
    have hterm (m : ℤ) : Ideal.Quotient.mk I (term m) ∈ q.range := by
      by_cases hm : m ≤ 0
      · let n := (-m).toNat
        have hn : -(n : ℤ) = m := by dsimp [n]; omega
        let p : reesAlgebra J :=
          ⟨Polynomial.monomial n (a.1.coeff m), reesAlgebra.monomial_mem.mpr (a.2 m)⟩
        refine ⟨p, ?_⟩
        change Ideal.Quotient.mk I (lift p) = Ideal.Quotient.mk I (term m)
        congr 1
        apply Subtype.ext
        change toNegative (Polynomial.monomial n (a.1.coeff m)) = C (a.1.coeff m) * T m
        rw [himage, hn]
      · have hpow : (-(m - 1)).toNat = 0 := by omega
        let b : A := ⟨C (a.1.coeff m) * T (m - 1), hmonomial _ _ (by rw [hpow, pow_zero]; simp)⟩
        have hbt : b * t = term m := by
          apply Subtype.ext
          change C (a.1.coeff m) * T (m - 1) * (t : LaurentPolynomial R) =
            C (a.1.coeff m) * T m
          rw [ht, mul_T_assoc, sub_add_cancel]
        have hzero : Ideal.Quotient.mk I t = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self t)
        rw [← hbt, map_mul, hzero, mul_zero]
        exact zero_mem _
    have ha : (∑ m ∈ a.1.coeff.support, term m) = a := by
      apply Subtype.ext
      change A.val (∑ m ∈ a.1.coeff.support, term m) = a.1
      rw [map_sum]
      simp only [Subalgebra.val_apply, term, ← single_eq_C_mul_T]
      conv_rhs => rw [← AddMonoidAlgebra.ofCoeff_coeff a.1, ← Finsupp.sum_single a.1.coeff]
      rw [AddMonoidAlgebra.ofCoeff_finsuppSum]
      rfl
    change Ideal.Quotient.mk I a ∈ q.range
    rw [← ha, map_sum]
    exact sum_mem fun m _ => hterm m
  obtain ⟨e, he⟩ := associatedGraded_reesQuotient_bridge J
  refine ⟨e.trans ((Ideal.quotEquivOfEq hker.symm).trans
    (q.quotientKerEquivOfSurjective hsurj)), ?_⟩
  intro n x y hy
  let p : reesAlgebra J := ⟨Polynomial.monomial n x, reesAlgebra.monomial_mem.mpr x.2⟩
  simp only [RingEquiv.trans_apply, he n x p rfl, Ideal.quotEquivOfEq_mk,
    RingHom.quotientKerEquivOfSurjective_apply_mk]
  change Ideal.Quotient.mk I (lift p) = Ideal.Quotient.mk I y
  congr 1
  exact Subtype.ext ((himage n x).trans hy.symm)

end HodgeAtoms
