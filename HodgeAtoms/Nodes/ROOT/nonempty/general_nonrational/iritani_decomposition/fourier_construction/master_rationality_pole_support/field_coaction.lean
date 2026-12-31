module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.RatFunc.Basic

public noncomputable section

open Polynomial
open scoped nonZeroDivisors

namespace HodgeAtoms

universe u

variable {K : Type u} [Field K]

/-- The leading coefficient at infinity of a rational function: the quotient of the leading
coefficients of its normalized numerator and denominator. -/
noncomputable def ratFuncLeadCoeff (f : RatFunc K) : K :=
  (RatFunc.num f).leadingCoeff / (RatFunc.denom f).leadingCoeff

/-- The leading coefficient at infinity is multiplicative on nonzero rational functions. -/
lemma ratFuncLeadCoeff_mul {f g : RatFunc K} (_hf : f ≠ 0) (_hg : g ≠ 0) :
    ratFuncLeadCoeff (f * g) = ratFuncLeadCoeff f * ratFuncLeadCoeff g := by
  have hrel := RatFunc.num_denom_mul f g
  have hlc := congrArg Polynomial.leadingCoeff hrel
  simp only [Polynomial.leadingCoeff_mul] at hlc
  have hF : (RatFunc.denom (f * g)).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero (f * g))
  have hB : (RatFunc.denom f).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero f)
  have hD : (RatFunc.denom g).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero g)
  rw [ratFuncLeadCoeff, ratFuncLeadCoeff, ratFuncLeadCoeff, div_mul_div_comm,
    div_eq_div_iff hF (mul_ne_zero hB hD)]
  exact hlc

/-- The leading coefficient at infinity of a quotient of polynomials is the quotient of their
leading coefficients. -/
lemma ratFuncLeadCoeff_algebraMap_div {p q : K[X]} (hq : q ≠ 0) :
    ratFuncLeadCoeff (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q) =
      p.leadingCoeff / q.leadingCoeff := by
  have hrel : (RatFunc.num (algebraMap K[X] (RatFunc K) p /
        algebraMap K[X] (RatFunc K) q)) * q =
      p * (RatFunc.denom (algebraMap K[X] (RatFunc K) p /
        algebraMap K[X] (RatFunc K) q)) :=
    (RatFunc.num_mul_eq_mul_denom_iff hq).mpr rfl
  have hlc := congrArg Polynomial.leadingCoeff hrel
  simp only [Polynomial.leadingCoeff_mul] at hlc
  have hq0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  have hd0 : (RatFunc.denom (algebraMap K[X] (RatFunc K) p /
        algebraMap K[X] (RatFunc K) q)).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (RatFunc.denom_ne_zero _)
  rw [ratFuncLeadCoeff, div_eq_div_iff hd0 hq0]
  exact hlc

/-- The polynomial map `K[X] → (RatFunc K)[X]` sending `X` to `t * X`, where `t` is the
variable of `RatFunc K`, and coefficients to constants in `RatFunc K`. -/
noncomputable def ratFuncScalePolynomialHom : K[X] →+* (RatFunc K)[X] :=
  Polynomial.eval₂RingHom (Polynomial.C.comp RatFunc.C)
    (Polynomial.C (RatFunc.X) * Polynomial.X)

/-- Coefficients of `ratFuncScalePolynomialHom p`. -/
lemma ratFuncScalePolynomialHom_coeff (p : K[X]) (n : ℕ) :
    (ratFuncScalePolynomialHom p).coeff n =
      RatFunc.C (p.coeff n) * (RatFunc.X : RatFunc K) ^ n := by
  classical
  rw [ratFuncScalePolynomialHom]
  change (Polynomial.eval₂ (Polynomial.C.comp RatFunc.C)
    (Polynomial.C (RatFunc.X) * Polynomial.X) p).coeff n = _
  rw [Polynomial.eval₂_eq_sum_range]
  rw [← Polynomial.lcoeff_apply (R := RatFunc K) n]
  rw [map_sum (Polynomial.lcoeff (RatFunc K) n)]
  have hterm : ∀ i : ℕ,
      (Polynomial.lcoeff (RatFunc K) n)
          ((Polynomial.C.comp RatFunc.C) (p.coeff i) *
            (Polynomial.C (RatFunc.X) * Polynomial.X) ^ i) =
        if n = i then RatFunc.C (p.coeff i) * (RatFunc.X : RatFunc K) ^ i else 0 := by
    intro i
    rw [Polynomial.lcoeff_apply]
    have hpow : (Polynomial.C (RatFunc.X) * Polynomial.X : (RatFunc K)[X]) ^ i =
        Polynomial.C ((RatFunc.X : RatFunc K) ^ i) * Polynomial.X ^ i := by
      rw [mul_pow, ← Polynomial.C_pow]
    rw [hpow]
    change (Polynomial.C (RatFunc.C (p.coeff i)) *
      (Polynomial.C ((RatFunc.X : RatFunc K) ^ i) * Polynomial.X ^ i)).coeff n = _
    rw [← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  simp only [hterm]
  by_cases hn : n ≤ p.natDegree
  · have hmem : n ∈ Finset.range (p.natDegree + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
    rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hne
      have hne' : ¬ n = i := fun h => hne h.symm
      simp [hne']
    · intro hnot
      exact absurd hmem hnot
  · have hlt : p.natDegree < n := Nat.lt_of_not_le hn
    have hpzero : p.coeff n = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hlt
    rw [hpzero]
    rw [Finset.sum_eq_zero]
    · simp
    · intro i hi
      have hi_le : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hne : ¬ n = i := by omega
      simp [hne]

/-- The scaling map on polynomials is injective. -/
lemma ratFuncScalePolynomialHom_injective :
    Function.Injective (ratFuncScalePolynomialHom (K := K)) := by
  intro p q h
  ext n
  have hc := congrArg (fun r : (RatFunc K)[X] => r.coeff n) h
  simp only [ratFuncScalePolynomialHom_coeff] at hc
  have ht : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  have h2 := mul_right_cancel₀ (pow_ne_zero n ht) hc
  exact RatFunc.C_injective h2

/-- The scaling map on polynomials preserves natural degree. -/
lemma ratFuncScalePolynomialHom_natDegree (p : K[X]) :
    (ratFuncScalePolynomialHom p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp [hp]
  · have ht : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
    have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [ratFuncScalePolynomialHom_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hN,
        map_zero, zero_mul]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [ratFuncScalePolynomialHom_coeff]
      have hlc_coeff : p.coeff p.natDegree ≠ 0 := by
        change p.leadingCoeff ≠ 0 at hlc
        exact hlc
      exact mul_ne_zero (fun h => hlc_coeff (RatFunc.C_injective (by simpa using h)))
        (pow_ne_zero _ ht)

/-- Leading coefficients under the scaling polynomial map. -/
lemma ratFuncScalePolynomialHom_leadingCoeff (p : K[X]) :
    (ratFuncScalePolynomialHom p).leadingCoeff =
      RatFunc.C (p.leadingCoeff) * (RatFunc.X : RatFunc K) ^ p.natDegree := by
  rw [Polynomial.leadingCoeff, ratFuncScalePolynomialHom_natDegree,
    ratFuncScalePolynomialHom_coeff, Polynomial.leadingCoeff]

/-- Coefficient extension to rational functions of a ring hom `K →+* RatFunc K`. -/
noncomputable def ratFuncLiftCoeff (Φ : K →+* RatFunc K) :
    RatFunc K →+* RatFunc (RatFunc K) := by
  have hmap : Function.Injective (Polynomial.mapRingHom Φ) := by
    simpa only [Polynomial.coe_mapRingHom] using
      Polynomial.map_injective Φ (RingHom.injective Φ)
  have halg : Function.Injective
      (algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))) :=
    RatFunc.algebraMap_injective (K := RatFunc K)
  exact RatFunc.liftRingHom
    ((algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))).comp
      (Polynomial.mapRingHom Φ))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (fun p q h => hmap (halg h)))

/-- Leading coefficients under the coefficient extension of a ring hom `K →+* RatFunc K`. -/
lemma ratFuncLeadCoeff_liftCoeff (Φ : K →+* RatFunc K) {f : RatFunc K} (hf : f ≠ 0) :
    ratFuncLeadCoeff (ratFuncLiftCoeff Φ f) = Φ (ratFuncLeadCoeff f) := by
  have hp : (RatFunc.num f).map Φ ≠ 0 := by
    intro h0
    apply RatFunc.num_ne_zero hf
    apply Polynomial.map_injective Φ (RingHom.injective Φ)
    simpa using h0
  have hq : (RatFunc.denom f).map Φ ≠ 0 := by
    intro h0
    apply RatFunc.denom_ne_zero f
    apply Polynomial.map_injective Φ (RingHom.injective Φ)
    simpa using h0
  rw [ratFuncLiftCoeff, RatFunc.liftRingHom_apply]
  simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom]
  rw [ratFuncLeadCoeff_algebraMap_div hq]
  simp only [Polynomial.leadingCoeff_map_of_injective (f := Φ) (RingHom.injective Φ)]
  rw [ratFuncLeadCoeff, map_div₀]

/-- The map `RatFunc K →+* RatFunc (RatFunc K)` induced by `X ↦ t * s` (with `t` the variable
of the source and `s` the variable of the target) and the coefficient embedding of `K`. -/
noncomputable def ratFuncSubstMul : RatFunc K →+* RatFunc (RatFunc K) := by
  have halg : Function.Injective
      (algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))) :=
    RatFunc.algebraMap_injective (K := RatFunc K)
  exact RatFunc.liftRingHom
    ((algebraMap (RatFunc K)[X] (RatFunc (RatFunc K))).comp
      ratFuncScalePolynomialHom)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (fun p q h => ratFuncScalePolynomialHom_injective (halg h)))

/-- Leading coefficients under the substitution `X ↦ t * s`. -/
lemma ratFuncLeadCoeff_substMul (u : (RatFunc K)ˣ) :
    ratFuncLeadCoeff (ratFuncSubstMul (u : RatFunc K)) =
      RatFunc.C (ratFuncLeadCoeff (u : RatFunc K)) *
        (RatFunc.X : RatFunc K) ^ (RatFunc.intDegree (u : RatFunc K)) := by
  set f : RatFunc K := (u : RatFunc K) with hfdef
  have hf : f ≠ 0 := by
    rw [hfdef]
    exact u.ne_zero
  have hp : RatFunc.num f ≠ 0 := RatFunc.num_ne_zero hf
  have hq : RatFunc.denom f ≠ 0 := RatFunc.denom_ne_zero f
  have hp' : ratFuncScalePolynomialHom (RatFunc.num f) ≠ 0 := by
    intro h0
    exact hp (ratFuncScalePolynomialHom_injective (by simpa using h0))
  have hq' : ratFuncScalePolynomialHom (RatFunc.denom f) ≠ 0 := by
    intro h0
    exact hq (ratFuncScalePolynomialHom_injective (by simpa using h0))
  have hA : (RatFunc.num f).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hp
  have hB : (RatFunc.denom f).leadingCoeff ≠ 0 :=
    Polynomial.leadingCoeff_ne_zero.mpr hq
  have ht : (RatFunc.X : RatFunc K) ≠ 0 := RatFunc.X_ne_zero
  rw [hfdef]
  rw [ratFuncSubstMul, RatFunc.liftRingHom_apply]
  simp only [RingHom.comp_apply]
  rw [ratFuncLeadCoeff_algebraMap_div hq']
  rw [ratFuncScalePolynomialHom_leadingCoeff, ratFuncScalePolynomialHom_leadingCoeff]
  rw [RatFunc.intDegree, ratFuncLeadCoeff, map_div₀, zpow_sub₀ ht]
  simp only [zpow_natCast]
  rw [div_mul_div_comm]

/-- Field-level coaction lemma (`3a`): for a coaction `Φ : K →+* RatFunc K` and a unit
`u : (RatFunc K)ˣ` satisfying the cocycle identity `u(s t) = Φ_t(u(s)) u(t)`, the leading
coefficient `g` at infinity of `u` satisfies `g t^a = Φ(g) u(t)`, where `a = intDegree u`. -/
theorem fieldCoactionLeadCoeff (Φ : K →+* RatFunc K) (u : (RatFunc K)ˣ)
    (hcocycle : ratFuncSubstMul (u : RatFunc K) =
      ratFuncLiftCoeff Φ (u : RatFunc K) * RatFunc.C (u : RatFunc K)) :
    RatFunc.C (ratFuncLeadCoeff (u : RatFunc K)) *
        (RatFunc.X : RatFunc K) ^ (RatFunc.intDegree (u : RatFunc K)) =
      Φ (ratFuncLeadCoeff (u : RatFunc K)) * (u : RatFunc K) := by
  have hf : (u : RatFunc K) ≠ 0 := u.ne_zero
  have hC : RatFunc.C (u : RatFunc K) ≠ 0 := by
    intro h0
    have h1 : (u : RatFunc K) = 0 := RatFunc.C_injective (by simpa using h0)
    exact hf h1
  have hlift : ratFuncLiftCoeff Φ (u : RatFunc K) ≠ 0 := by
    intro h0
    have h1 : (u : RatFunc K) = 0 :=
      (RingHom.injective (ratFuncLiftCoeff Φ)) (by simpa using h0)
    exact hf h1
  have hlead := congrArg ratFuncLeadCoeff hcocycle
  rw [ratFuncLeadCoeff_substMul u, ratFuncLeadCoeff_mul hlift hC,
      ratFuncLeadCoeff_liftCoeff Φ hf] at hlead
  have hC' : ratFuncLeadCoeff (RatFunc.C (u : RatFunc K) : RatFunc (RatFunc K)) =
      (u : RatFunc K) := by
    simp [ratFuncLeadCoeff]
  rw [hC'] at hlead
  exact hlead

end HodgeAtoms
