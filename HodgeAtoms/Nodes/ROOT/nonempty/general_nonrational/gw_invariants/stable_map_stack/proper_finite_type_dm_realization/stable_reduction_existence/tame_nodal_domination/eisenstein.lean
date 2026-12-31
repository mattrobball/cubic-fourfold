module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
import TauCeti.RingTheory.Polynomial.Eisenstein.DiscreteValuationRing
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Localization.Integral
import TauCeti.RingTheory.DedekindDomain.IntegralClosure
import TauCeti.RingTheory.DiscreteValuationRing.Length
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.RingTheory.Polynomial.Resultant.AdjoinRoot
import StacksFrontier.RingTheory.DiscreteValuationRing.EppWildCaseReduction

public section

open Polynomial

universe u

namespace HodgeAtoms.Stack

/-- Given an abstract finite separable field extension `L` of `K` and an element `x : L`
with `x ^ e` equal to the image of a uniformizer `π` of `R`, where `e` is the degree of
`L` over `K`, there is a finite extension of discrete valuation rings obtained from a
maximal ideal of the integral closure of `R` in `L` containing `x`, in which the image of
`x` is a uniformizer. Irreducibility follows from the ramification index bound
`Ideal.ramificationIdx_le_finrank`: the valuation of `π` at the chosen place is `e` times
the valuation of `x`, and at most `e`. -/
theorem exists_finiteDVRExtension_pow_eq_of_field {R K L : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] [Field L]
    [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] [Algebra R L]
    [IsScalarTower R K L] {π : R} (hπ : Irreducible π) {e : ℕ} (he : 0 < e) (x : L)
    (hx : x ^ e = algebraMap R L π) (hfin : Module.finrank K L = e) :
    ∃ (E : TauCeti.FiniteDVRExtension R K) (ρ : E.localRing),
      ρ ^ e = algebraMap R E.localRing π ∧ Irreducible ρ := by
  classical
  haveI : Module.Finite R (integralClosure R L) := IsIntegralClosure.finite R K L _
  haveI : IsFractionRing (integralClosure R L) L :=
    integralClosure.isFractionRing_of_finite_extension K L
  haveI : IsDedekindDomain (integralClosure R L) :=
    TauCeti.integralClosure.isDedekindDomain R K L
  have hinjKL : Function.Injective (algebraMap K L) :=
    FaithfulSMul.algebraMap_injective (R := K) (A := L)
  have hinjRKL : Function.Injective (algebraMap R L) := by
    rw [IsScalarTower.algebraMap_eq R K L]
    exact hinjKL.comp (IsFractionRing.injective R K)
  have hinjRL : Function.Injective (algebraMap R (integralClosure R L)) := by
    intro a b hab
    have h2 := congrArg (algebraMap (integralClosure R L) L) hab
    rw [← IsScalarTower.algebraMap_apply R (integralClosure R L) L a,
      ← IsScalarTower.algebraMap_apply R (integralClosure R L) L b] at h2
    have h3 : algebraMap R K a = algebraMap R K b := hinjKL (by
      rw [← IsScalarTower.algebraMap_apply R K L a, ← IsScalarTower.algebraMap_apply R K L b]
      exact h2)
    exact (IsFractionRing.injective R K) h3
  haveI : Module.IsTorsionFree R (integralClosure R L) := by
    refine ⟨fun {r} hr ↦ ?_⟩
    intro x y hxy
    have hr0 : r ≠ 0 := isRegular_iff_ne_zero.mp hr
    have hrL : algebraMap R L r ≠ 0 :=
      (map_eq_zero_iff _ hinjRKL).not.mpr hr0
    have h2 : algebraMap R L r * (x : L) = algebraMap R L r * (y : L) := by
      have h := congrArg (fun b : integralClosure R L ↦ (b : L)) hxy
      have hsmul : (r • (x : L)) = r • (y : L) := h
      rwa [Algebra.smul_def, Algebra.smul_def] at hsmul
    exact Subtype.ext (mul_left_cancel₀ hrL h2)
  haveI : NoZeroSMulDivisors R (integralClosure R L) := by
    refine ⟨fun {r x} hxy ↦ ?_⟩
    by_cases hr : r = 0
    · exact Or.inl hr
    · right
      have hrL : algebraMap R L r ≠ 0 := (map_eq_zero_iff _ hinjRKL).not.mpr hr
      have h2 : algebraMap R L r * (x : L) = 0 := by
        have h := congrArg (fun b : integralClosure R L ↦ (b : L)) hxy
        have hsmul : r • (x : L) = 0 := h
        rwa [Algebra.smul_def] at hsmul
      have hx0 : (x : L) = 0 := (mul_eq_zero.mp h2).resolve_left hrL
      exact Subtype.ext hx0
  have hxint : IsIntegral R x := by
    refine ⟨X ^ e - C π, Polynomial.monic_X_pow_sub_C π he.ne', ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, hx,
      sub_self]
  set ρC : integralClosure R L := ⟨x, hxint⟩ with hρC
  have hρCpow : ρC ^ e = algebraMap R (integralClosure R L) π := by
    apply Subtype.ext
    show x ^ e = algebraMap R L π
    exact hx
  have hxne : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow he.ne'] at hx
    exact hπ.ne_zero (hinjRKL (by rw [map_zero]; exact hx.symm))
  have hρCne : ρC ≠ 0 := by
    intro h0
    apply hxne
    have hcoe : (ρC : L) = x := rfl
    have h00 : ((0 : integralClosure R L) : L) = 0 := rfl
    rw [← hcoe, h0, h00]
  have hspan : Ideal.span {ρC} ≠ ⊤ := by
    intro htop
    have hunitC : IsUnit ρC := Ideal.span_singleton_eq_top.mp htop
    have hπCunit : IsUnit (algebraMap R (integralClosure R L) π) := by
      have h := hunitC.pow e
      rwa [hρCpow] at h
    obtain ⟨w, hw⟩ := hπCunit.exists_right_inv
    have hwL : algebraMap R L π * (w : L) = 1 := by
      have h2 : ((algebraMap R (integralClosure R L) π * w : integralClosure R L) : L) = 1 := by
        rw [hw]
        rfl
      have hcoe : ((algebraMap R (integralClosure R L) π : integralClosure R L) : L) =
          algebraMap R L π :=
        (IsScalarTower.algebraMap_apply R (integralClosure R L) L π).symm
      rw [Subalgebra.coe_mul, hcoe] at h2
      exact h2
    have hwint : IsIntegral R (w : L) := w.2
    have hwKeq : (w : L) = algebraMap K L (algebraMap R K π)⁻¹ := by
      have h3 : algebraMap K L (algebraMap R K π) * (w : L) = 1 := by
        rw [IsScalarTower.algebraMap_apply R K L π] at hwL
        exact hwL
      have h4 : (w : L) = (algebraMap K L (algebraMap R K π))⁻¹ :=
        eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h3)
      rw [h4]
      exact (map_inv₀ (algebraMap K L) _).symm
    have hintK : IsIntegral R (algebraMap R K π)⁻¹ := by
      have h1 : IsIntegral R (algebraMap K L (algebraMap R K π)⁻¹) := by
        rw [← hwKeq]
        exact hwint
      exact isIntegral_algebraMap_iff.mp h1
    have hmem : (algebraMap R K π)⁻¹ ∈ integralClosure R K := hintK
    have hbot : integralClosure R K = ⊥ := by
      rw [IsIntegrallyClosed.integralClosure_eq_bot_iff]
      exact inferInstance
    rw [hbot] at hmem
    obtain ⟨r, hr⟩ := Algebra.mem_bot.mp hmem
    have h1 : π * r = 1 := by
      apply (IsFractionRing.injective R K)
      rw [map_mul, hr, map_one]
      exact mul_inv_cancel₀ (by
        intro h0
        exact hπ.ne_zero ((IsFractionRing.injective R K) (by simp [h0])))
    exact hπ.not_isUnit (IsUnit.of_mul_eq_one r h1)
  obtain ⟨P, hPmax, hPspan⟩ := Ideal.exists_le_maximal (Ideal.span {ρC}) hspan
  haveI : P.IsPrime := hPmax.isPrime
  have hρCP : ρC ∈ P := hPspan (Ideal.mem_span_singleton_self ρC)
  have hpow_mem : ∀ n : ℕ, ρC ^ (n + 1) ∈ P := fun n ↦
    hPspan (Ideal.mem_span_singleton.mpr ⟨ρC ^ n, pow_succ' ρC n⟩)
  have hπunder : π ∈ P.under R := by
    show algebraMap R (integralClosure R L) π ∈ P
    rw [← hρCpow]
    obtain ⟨n, hn⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
    rw [hn]
    exact hpow_mem n
  have hunder_le : P.under R ≤ IsLocalRing.maximalIdeal R := by
    intro x hx
    rw [IsLocalRing.mem_maximalIdeal]
    intro hxunit
    have hxP : algebraMap R (integralClosure R L) x ∈ P := hx
    exact hPmax.ne_top (Ideal.eq_top_of_isUnit_mem P hxP (hxunit.map _))
  have hunder_ge : IsLocalRing.maximalIdeal R ≤ P.under R := by
    rw [hπ.maximalIdeal_eq]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπunder)
  haveI : P.LiesOver (IsLocalRing.maximalIdeal R) := ⟨le_antisymm hunder_ge hunder_le⟩
  set ρS : Localization.AtPrime P := algebraMap (integralClosure R L) (Localization.AtPrime P) ρC with hρSdef
  have hpowS : ρS ^ e = algebraMap R (Localization.AtPrime P) π := by
    rw [hρSdef, ← map_pow, hρCpow]
    exact IsScalarTower.algebraMap_apply R (integralClosure R L) (Localization.AtPrime P) π
  have hρSne : ρS ≠ 0 := by
    intro h0
    have hinj : Function.Injective
        (algebraMap (integralClosure R L) (Localization.AtPrime P)) :=
      FaithfulSMul.algebraMap_injective (integralClosure R L) (Localization.AtPrime P)
    exact hρCne (hinj (by rw [map_zero]; exact h0))
  have hPbot : P ≠ ⊥ := by
    intro h0
    apply hρCne
    have hmem : ρC ∈ (⊥ : Ideal (integralClosure R L)) := h0.symm ▸ hρCP
    exact Ideal.mem_bot.mp hmem
  haveI : IsDiscreteValuationRing (Localization.AtPrime P) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hPbot _
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P)
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hρSne hϖ
  have hρSmem : ρS ∈ IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    rw [hρSdef, ← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hρCP
  have hmpos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exfalso
      rw [h0, pow_zero, mul_one] at hu
      exact (IsLocalRing.mem_maximalIdeal ρS).mp hρSmem (hu ▸ u.isUnit)
    · exact h0
  -- The ramification bound: the valuation of `π` at `P` is `m * e`, and at most `e`.
  have hbound : Ideal.ramificationIdx P R ≤ e := by
    have hle := Ideal.ramificationIdx_le_finrank (integralClosure R L) K L
      (p := IsLocalRing.maximalIdeal R) P
    rw [hfin] at hle
    have heq : Ideal.ramificationIdx' (IsLocalRing.maximalIdeal R) P
        = Ideal.ramificationIdx P R := by
      have hne : (IsLocalRing.maximalIdeal R) ≠ ⊥ := by
        rw [hπ.maximalIdeal_eq]
        intro hbot
        exact hπ.ne_zero (Ideal.mem_bot.mp (hbot ▸ Ideal.mem_span_singleton_self π))
      exact Ideal.ramificationIdx'_eq_ramificationIdx _ _ hne
    rw [heq] at hle
    exact hle
  have hvalπ : Ideal.ramificationIdx P R = m * e := by
    rw [Ideal.ramificationIdx_def]
    have hunder : (Ideal.under R P) = IsLocalRing.maximalIdeal R :=
      le_antisymm hunder_le hunder_ge
    rw [hunder, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton, ← hpowS]
    have hlen := IsDiscreteValuationRing.length_quotient_span_singleton_eq_addVal (ρS ^ e)
    rw [hlen]
    have hπeq : ρS ^ e = ((u ^ e : (Localization.AtPrime P)ˣ) : Localization.AtPrime P) * ϖ ^ (m * e) := by
      rw [hu, mul_pow, ← pow_mul, Units.val_pow_eq_pow_val]
    rw [hπeq, IsDiscreteValuationRing.addVal_def' (u ^ e) hϖ (m * e)]
    simp
  have hm1 : m = 1 := by
    have hle : m * e ≤ e := hvalπ ▸ hbound
    rcases Nat.lt_or_ge m 2 with hlt | hge
    · omega
    · exfalso
      have h2 : 2 * e ≤ m * e := Nat.mul_le_mul_right e hge
      omega
  have hassoc : Associated ϖ ρS := by
    refine ⟨u, ?_⟩
    rw [hu, hm1, pow_one, mul_comm]
  have hirrS : Irreducible ρS := hassoc.irreducible_iff.mp hϖ
  -- The package built directly with carriers `L` and `Localization.AtPrime P` on the nose,
  -- so `ρS` itself is the witness in its local ring.
  letI : P.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal P (IsLocalRing.maximalIdeal R)
  let E : TauCeti.FiniteDVRExtension R K :=
    { extensionField := L,
      prime := P,
      localRing := Localization.AtPrime P,
      fractionAlgebra := IsLocalization.localizationAlgebraOfSubmonoidLe _ _ P.primeCompl
        (nonZeroDivisors _) P.primeCompl_le_nonZeroDivisors,
      fractionTower := IsLocalization.localization_isScalarTower_of_submonoid_le _ _ _ _ _ }
  refine ⟨E, ρS, ?_, ?_⟩
  · exact hpowS
  · exact hirrS

/-- For every positive `e` there is a finite extension of discrete valuation rings obtained
by adjoining an `e`-th root of a uniformizer: a chosen place of the field
`K[X] ⧸ (X ^ e - π)`, with the root as a uniformizer of the local ring, by
`exists_finiteDVRExtension_pow_eq_of_field` applied to the abstract field. -/
theorem exists_finiteDVRExtension_pow_eq {R K : Type u} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Algebra ℚ R] [Field K] [Algebra R K] [IsFractionRing R K]
    {π : R} (hπ : Irreducible π) {e : ℕ} (he : 0 < e) :
    ∃ (E : TauCeti.FiniteDVRExtension R K) (ρ : E.localRing),
      ρ ^ e = algebraMap R E.localRing π ∧ Irreducible ρ := by
  classical
  haveI : CharZero K := by
    letI : Algebra ℚ K := ((algebraMap R K).comp (algebraMap ℚ R)).toAlgebra
    haveI : IsScalarTower ℚ R K := .of_algebraMap_eq' rfl
    exact algebraRat.charZero K
  have hπK : algebraMap R K π ≠ 0 := by
    intro h0
    exact hπ.ne_zero ((IsFractionRing.injective R K) (by simp [h0]))
  have hfEis := TauCeti.isEisensteinAt_X_pow_sub_C_of_irreducible hπ he
  have hirrR : Irreducible (X ^ e - C π : R[X]) := by
    refine hfEis.irreducible
      (inferInstance : (IsLocalRing.maximalIdeal R).IsMaximal).isPrime ?_ ?_
    · exact (Polynomial.monic_X_pow_sub_C π he.ne').isPrimitive
    · simp [he]
  have hirrK : Irreducible ((X ^ e - C π).map (algebraMap R K)) :=
    (Polynomial.monic_X_pow_sub_C π he.ne').irreducible_iff_irreducible_map_fraction_map.mp
      hirrR
  haveI : Fact (Irreducible ((X ^ e - C π).map (algebraMap R K))) := ⟨hirrK⟩
  haveI : FiniteDimensional K (AdjoinRoot ((X ^ e - C π).map (algebraMap R K))) :=
    (AdjoinRoot.powerBasis hirrK.ne_zero).finite
  have hmap_eq : ((X ^ e - C π : R[X]).map (algebraMap R K)) =
      (X ^ e - C (algebraMap R K π) : K[X]) := by simp
  haveI : Algebra.IsSeparable K (AdjoinRoot ((X ^ e - C π).map (algebraMap R K))) := by
    have ha : algebraMap R K π ≠ 0 := hπK
    have hsep : (X ^ e - C (algebraMap R K π) : K[X]).Separable := by
      rw [Polynomial.separable_def]
      have hderiv : Polynomial.derivative (X ^ e - C (algebraMap R K π) : K[X]) =
          C (e : K) * X ^ (e - 1) := by
        simp [Polynomial.derivative_sub, Polynomial.derivative_X_pow, he.ne']
      rw [hderiv]
      have hX0 : (X : K[X]) = X - C (0 : K) := by simp
      have hndvd : ¬ (X : K[X]) ∣ (X ^ e - C (algebraMap R K π) : K[X]) := by
        rw [hX0, Polynomial.dvd_iff_isRoot]
        simp [Polynomial.IsRoot, he.ne', ha]
      have hX : IsCoprime (X ^ e - C (algebraMap R K π) : K[X]) X := by
        refine ⟨C (-(algebraMap R K π)⁻¹), C ((algebraMap R K π)⁻¹) * X ^ (e - 1), ?_⟩
        have hpow : (C ((algebraMap R K π)⁻¹) * X ^ (e - 1)) * X =
            C ((algebraMap R K π)⁻¹) * X ^ e := by
          rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel he]
        rw [hpow, mul_sub]
        simp only [map_neg, neg_mul, ← map_mul, inv_mul_cancel₀ ha, map_one]
        ring
      have hCX : IsCoprime (X ^ e - C (algebraMap R K π) : K[X]) (X ^ (e - 1)) :=
        hX.pow_right
      have heK : (e : K) ≠ 0 := by exact_mod_cast he.ne'
      have hunit : IsCoprime (X ^ e - C (algebraMap R K π) : K[X]) (C (e : K) : K[X]) := by
        refine ⟨0, C ((e : K)⁻¹), ?_⟩
        simp only [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ heK, map_one]
      exact hunit.mul_right hCX
    rw [← hmap_eq] at hsep
    exact Stacks.AdjoinRoot.isSeparable_of_separable
      (by rw [hmap_eq]; exact Polynomial.monic_X_pow_sub_C _ he.ne') hsep
  haveI : IsScalarTower R K (AdjoinRoot ((X ^ e - C π).map (algebraMap R K))) :=
    .of_algebraMap_eq' rfl
  have hx : (AdjoinRoot.root ((X ^ e - C π).map (algebraMap R K))) ^ e =
      algebraMap R (AdjoinRoot ((X ^ e - C π).map (algebraMap R K))) π := by
    have h := AdjoinRoot.aeval_eq (f := (X ^ e - C (algebraMap R K π) : K[X]))
      (X ^ e - C (algebraMap R K π))
    rw [AdjoinRoot.mk_self] at h
    simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h
    have h2 : (AdjoinRoot.root (X ^ e - C (algebraMap R K π) : K[X])) ^ e =
        algebraMap K (AdjoinRoot (X ^ e - C (algebraMap R K π) : K[X])) (algebraMap R K π) :=
      sub_eq_zero.mp h
    rw [← hmap_eq] at h2
    exact h2
  have hfin : Module.finrank K (AdjoinRoot ((X ^ e - C π).map (algebraMap R K))) = e := by
    have hb := AdjoinRoot.powerBasis hirrK.ne_zero
    have hdim : (AdjoinRoot.powerBasis hirrK.ne_zero).dim =
        ((X ^ e - C π).map (algebraMap R K)).natDegree := rfl
    have hnat : ((X ^ e - C π).map (algebraMap R K)).natDegree = e := by
      rw [hmap_eq]
      exact Polynomial.natDegree_X_pow_sub_C (algebraMap R K π)
    rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis hirrK.ne_zero).basis]
    simp [hdim, hnat]
  exact exists_finiteDVRExtension_pow_eq_of_field hπ he _ hx hfin

end HodgeAtoms.Stack
