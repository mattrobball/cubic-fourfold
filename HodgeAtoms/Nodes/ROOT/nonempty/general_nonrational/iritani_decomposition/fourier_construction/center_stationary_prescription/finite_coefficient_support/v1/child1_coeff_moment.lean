module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient
public import HodgeAtoms.Nodes.«def».iritani.center_stationary_term
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_root_mul.inverse_variable_mul
import HodgeAtoms.Nodes.«def».iritani.iritani_center_ramified_gaussian_coefficient.api
import HodgeAtoms.Nodes.«def».iritani_center_formal_gaussian_prescription.api
import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.«def».iritani.center_stationary_term.api
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.normalization_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.center_stationary_prescription.finite_coefficient_support.v1.child1_coeff_moment_normal_factor_coeff
import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.center_stationary_prescription.finite_coefficient_support.v1.child1_coeff_moment_weighted_coeff_lt_order_vanish
import TauCeti.RingTheory.PowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Expand
import TauCeti.RingTheory.PowerSeries.Exp.Subst
public section
open scoped BigOperators
namespace HodgeAtoms
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

/- Local Gaussian moment sum of a polynomial coefficient. -/
local notation "msum " z:max p:max =>
  ∑ n ∈ Finset.range (Polynomial.natDegree p / 2 + 1),
    PowerSeries.coeff n (formalGaussianStationaryMoments ((p : Polynomial _) : PowerSeries _)) *
      z ^ n

set_option quotPrecheck false
open PowerSeries

private theorem stationaryAntidiag (D n : ℕ) (hn : n ≤ D) (a : ℕ →₀ ℕ) :
    a ∈ (Finset.range D).weightedFinsuppAntidiag Nat.succPNat n ↔
      a.sum (fun k m => (k + 1) * m) = n := by
  rw [Finset.mem_weightedFinsuppAntidiag]
  simp only [Nat.succPNat_coe]
  have hsum (h : a.support ⊆ Finset.range D) :
      ∑ i ∈ Finset.range D, (i + 1) * a i = a.sum (fun k m => (k + 1) * m) :=
    (Finset.sum_subset h (f := fun i => (i + 1) * a i) fun i _ hi =>
      by simp [Finsupp.notMem_support_iff.mp hi]).symm
  constructor
  · rintro ⟨hs, h⟩
    exact (hsum hs).symm.trans h
  intro h
  have hs : a.support ⊆ Finset.range D := by
    intro i hi
    have h1 : (i + 1) * a i ≤ D :=
      (Finset.single_le_sum (f := fun k => (k + 1) * a k) (fun _ _ => Nat.zero_le _) hi).trans
        (h.le.trans hn)
    have := Nat.le_mul_of_pos_right (i + 1) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    exact Finset.mem_range.mpr (by omega)
  exact ⟨hs, (hsum hs).trans h⟩

/-- Truncate before factoring the exponential, then collect the multiplicities. -/
private theorem stationaryExpCoeff {A : Type*} [CommRing A] [Algebra ℚ A]
    (g : PowerSeries A) (hg : constantCoeff g = 0) (D : ℕ)
    (s : Finset (ℕ →₀ ℕ)) (hs : ∀ a, a ∈ s ↔ a.sum (fun k n => (k + 1) * n) ≤ D)
    (n : ℕ) (hn : n ≤ D) :
    coeff n (subst g (exp A)) =
      ∑ a ∈ s, if a.sum (fun k m => (k + 1) * m) = n then
        a.prod (fun k m => coeff (k + 1) g ^ m * algebraMap ℚ A ((m.factorial : ℚ)⁻¹))
      else 0 := by
  classical
  let b (k : ℕ) := coeff (k + 1) g
  let f (k : ℕ) : PowerSeries A := C (b k) * X ^ (k + 1)
  have hf (i : ℕ) : constantCoeff (f i) = 0 := by simp [f]
  let t := ∑ i ∈ Finset.range D, f i
  have ht : constantCoeff t = 0 := by simp [t, hf]
  have htr : trunc (D + 1) g = trunc (D + 1) t := by
    ext k
    rw [coeff_trunc, coeff_trunc]
    split
    · rename_i hk
      cases k with
      | zero => simp [coeff_zero_eq_constantCoeff, hg, ht]
      | succ k =>
        simp [t, f, coeff_C_mul, coeff_X_pow, b, show k < D by omega]
    · rfl
  have he (i : ℕ) :
      subst (f i) (exp A) = expand (Nat.succPNat i) (Nat.succPNat i).ne_zero (rescale (b i) (exp A)) := by
    rw [expand_apply, rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X' (b i))
      (HasSubst.X_pow (Nat.succPNat i).ne_zero), subst_smul (HasSubst.X_pow (Nat.succPNat i).ne_zero),
      subst_X (HasSubst.X_pow (Nat.succPNat i).ne_zero), smul_eq_C_mul]
    rfl
  rw [← coeff_trunc_comp_trunc (exp A) hg (Nat.lt_succ_of_le hn) (Nat.lt_succ_of_le hn),
    htr, coeff_trunc_comp_trunc _ ht (Nat.lt_succ_of_le hn) (Nat.lt_succ_of_le hn)]
  unfold t
  rw [TauCeti.subst_exp_sum (fun i _ => HasSubst.of_constantCoeff_zero' (hf i))]
  simp_rw [he]
  rw [coeff_prod_expand, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun a ha => ?_
  · ext a
    rw [stationaryAntidiag D n hn, Finset.mem_filter, hs]
    exact ⟨fun h => ⟨h.le.trans hn, h⟩, And.right⟩
  · have h := (Finset.mem_weightedFinsuppAntidiag.mp
      ((stationaryAntidiag D n hn a).mpr (Finset.mem_filter.mp ha).2)).1
    simp only [coeff_rescale, coeff_exp, one_div, b]
    exact (Finset.prod_subset h (f := fun i => coeff (i + 1) g ^ a i *
      algebraMap ℚ A (((a i).factorial : ℚ)⁻¹)) fun i _ hi => by
        simp [Finsupp.notMem_support_iff.mp hi]).symm

private theorem stationarySubst {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : ℕ) (s : Finset ι) (d : ι → ℕ) (b : ι → R)
    (f : PowerSeries R) (hf : ∀ k ≤ D, coeff k f = ∑ i ∈ s, if d i = k then b i else 0)
    (v x : PowerSeries A) (hx : constantCoeff x = 0) :
    coeff D (v * subst x f) =
      ∑ i ∈ s, algebraMap R A (b i) * coeff D (v * x ^ d i) := by
  rw [coeff_mul_subst_eq_sum_range v f hx]
  rw [Finset.sum_congr (show Finset.range (D + 1) = Finset.range (D + 1) from rfl)
    (f := fun k => coeff k f • coeff D (v * x ^ k))
    (g := fun k => (∑ i ∈ s, if d i = k then b i else 0) • coeff D (v * x ^ k))
    (fun k hk => by rw [hf k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))])]
  simp only [Finset.sum_smul, ite_smul, zero_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_ite_eq, Algebra.smul_def]
  split
  · rfl
  · rename_i hi
    rw [Finset.mem_range, not_lt] at hi
    have hz : coeff D (v * x ^ d i) = 0 := by
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [coeff_pow_eq_zero_of_lt hx (show p.2 < d i by omega), mul_zero]
    rw [hz, mul_zero]

private theorem stationaryMul {A : Type*} [CommRing A] (D : ℕ)
    (u v : PowerSeries A) :
    coeff D (u * v) = ∑ i ∈ Finset.range (D + 1), coeff i v * coeff D (u * X ^ i) := by
  have he : subst (X : PowerSeries A) v = v := by
    simp
  simpa only [he, smul_eq_mul] using coeff_mul_subst_eq_sum_range u v constantCoeff_X D

local notation "linExp " a:max => rescale (Polynomial.C a * Polynomial.X) (exp (Polynomial _))

private theorem stationaryLinear {R : Type*} [CommRing R] [Algebra ℚ R]
    (a : R) (k : ℕ) :
    coeff k (linExp a) =
      Polynomial.C (a ^ k * algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * Polynomial.X ^ k := by
  rw [coeff_rescale, coeff_exp, one_div, mul_pow, map_mul, map_pow,
    Polynomial.algebraMap_apply]
  ring

/-- Isolate the divisor, Jacobian and inverse-coordinate exponentials. -/
private theorem stationarySplit {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : PowerSeries (Polynomial R)) (c q : ℚ) (ρ zi : R) (N : ℤ) (k : ℕ) :
    A * linExp (algebraMap ℚ R (1 - q / 2 - (N : ℚ)) - ρ * zi) *
      (C (Polynomial.C (algebraMap ℚ R c)) * X ^ 2 *
       rescale (-Polynomial.X) (exp (Polynomial R))) ^ k =
    C (Polynomial.C (algebraMap ℚ R c ^ k)) *
      (A * X ^ (2 * k) * linExp (-ρ * zi - algebraMap ℚ R (q / 2)) *
        linExp (1 : R) * linExp (algebraMap ℚ R ((-(N + k) : ℤ) : ℚ))) := by
  have h : linExp (algebraMap ℚ R (1 - q / 2 - (N : ℚ)) - ρ * zi) *
        rescale (-Polynomial.X) (exp (Polynomial R)) ^ k =
      linExp (-ρ * zi - algebraMap ℚ R (q / 2)) * linExp (1 : R) *
        linExp (algebraMap ℚ R ((-(N + k) : ℤ) : ℚ)) := by
    rw [← map_pow, exp_pow_eq_rescale_exp, rescale_rescale, exp_mul_exp_eq_exp_add,
      exp_mul_exp_eq_exp_add, exp_mul_exp_eq_exp_add]
    congr 2
    push_cast
    simp only [neg_mul, map_sub, map_neg, map_add, map_one, map_natCast, map_intCast]
    ring
  rw [mul_pow, mul_pow, ← pow_mul, map_pow, map_pow]
  rw [show ∀ a b c d e : PowerSeries (Polynomial R), a * b * (c * d * e) = c * (a * d * (b * e))
    from fun _ _ _ _ _ => by ring, h]
  simp only [mul_assoc]

private theorem stationaryPhasePoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (g : PowerSeries (Polynomial R)) (e : ℕ → R)
    (he : ∀ k, coeff (k + 1) g = Polynomial.C (e k) * Polynomial.X ^ (k + 3))
    (a : ℕ →₀ ℕ) :
    a.prod (fun k m => coeff (k + 1) g ^ m *
      algebraMap ℚ (Polynomial R) ((m.factorial : ℚ)⁻¹)) =
    Polynomial.C (a.prod fun k m => e k ^ m * algebraMap ℚ R ((m.factorial : ℚ)⁻¹)) *
      Polynomial.X ^ (a.sum fun k m => (k + 3) * m) := by
  simp only [Finsupp.prod, Finsupp.sum, map_prod, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [he, mul_pow, pow_mul, map_mul, map_pow, Polynomial.algebraMap_apply]
  ring

private theorem stationaryThreeLinear {R : Type*} [CommRing R] [Algebra ℚ R]
    (A : PowerSeries (Polynomial R)) (D l : ℕ) (v w : R)
    (S : Finset (ℕ →₀ ℕ)) (b : (ℕ →₀ ℕ) → R)
    (h : ∀ n ≤ D, coeff n A = ∑ a ∈ S,
      if (a.sum fun k m => (k + 1) * m) = n then
        Polynomial.C (b a) * Polynomial.X ^ (a.sum fun k m => (k + 3) * m) else 0) :
    coeff D (A * X ^ l * linExp v * linExp (1 : R) * linExp w) =
      ∑ i ∈ Finset.range (D + 1), ∑ j ∈ Finset.range (D + 1), ∑ d ∈ Finset.range (D + 1),
        ∑ a ∈ S, if l + (a.sum fun k m => (k + 1) * m) + i + j + d = D then
          Polynomial.C (b a * (w ^ i * algebraMap ℚ R ((i.factorial : ℚ)⁻¹)) *
            algebraMap ℚ R ((j.factorial : ℚ)⁻¹) * (v ^ d * algebraMap ℚ R ((d.factorial : ℚ)⁻¹))) *
              Polynomial.X ^ ((a.sum fun k m => (k + 3) * m) + i + j + d)
        else 0 := by
  rw [stationaryMul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_right_comm _ (linExp (1 : R)), stationaryMul D _ (linExp (1 : R)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_right_comm _ (linExp v), mul_right_comm _ (linExp v),
    stationaryMul D _ (linExp v), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [mul_assoc A, mul_assoc A, mul_assoc A]
  simp only [← pow_add, coeff_mul_X_pow']
  by_cases hl : l + i + j + d ≤ D
  · rw [ite_eq_left hl, h _ (by omega), Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [show ((a.sum fun k m => (k + 1) * m) = D - (l + i + j + d)) ↔
        l + (a.sum fun k m => (k + 1) * m) + i + j + d = D by omega]
    split
    · simp only [stationaryLinear, one_pow, one_mul, map_mul, pow_add]
      ring
    · simp only [mul_zero]
  · rw [ite_eq_right hl, mul_zero, mul_zero, mul_zero]
    exact (Finset.sum_eq_zero fun a _ => ite_eq_right (by omega)).symm

local notation "NT " r:max => (Fin r → ℕ →₀ ℕ) × (Fin r → ℕ) ×
  (Option (Fin r) → ℕ) × (Fin r → ℕ)
local notation "ndeg " t:max => (∑ a, (t.1 a).sum fun k n => (k + 1) * n) +
  (∑ a, (t.2.1 a + t.2.2.2 a)) + (∑ a, t.2.2.1 a)
local notation "pdeg " a:max => (a).sum (fun k n => (k + 1) * n)
local notation "udeg " a:max => (a).sum (fun k n => (k + 3) * n)

private theorem stationaryNormalFinite (r D : ℕ)
    (S : Finset (ℕ →₀ ℕ)) (hs : ∀ a, a ∈ S ↔ pdeg a ≤ D) :
    {t : NT r | ndeg t ≤ D}.Finite := by
  have h1 : {v : Fin r → ℕ →₀ ℕ | ∀ i, pdeg (v i) ≤ D}.Finite :=
    by
      simp only [← hs]
      exact Set.Finite.pi' (fun _ : Fin r => S.finite_toSet)
  have h2 : {v : Fin r → ℕ | ∀ i, v i ≤ D}.Finite :=
    Set.Finite.pi' (fun _ : Fin r => Set.finite_Iic D)
  have h3 : {v : Option (Fin r) → ℕ | ∀ i, v i ≤ D}.Finite :=
    Set.Finite.pi' (fun _ : Option (Fin r) => Set.finite_Iic D)
  refine (h1.prod (h2.prod (h3.prod h2))).subset ?_
  intro t ht
  change ndeg t ≤ D at ht
  have hb (i : Fin r) := Finset.single_le_sum
    (f := fun a => t.2.1 a + t.2.2.2 a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · have := Finset.single_le_sum (f := fun a => pdeg (t.1 a))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · have := hb i
    omega
  · have := Finset.single_le_sum (f := t.2.2.1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · have := hb i
    omega

local notation "phaseScalar " zi:max k:max =>
  (-(algebraMap ℚ _ (((k + 2 : ℕ) : ℚ) / ((k + 3).factorial : ℚ))) * zi)
local notation "phaseProd " zi:max a:max =>
  (a).prod (fun k n => (phaseScalar zi k) ^ n * algebraMap ℚ _ (((n).factorial : ℚ)⁻¹))
local notation "facInv " n:max => (algebraMap ℚ _ (((n).factorial : ℚ)⁻¹))
local notation "rr " D:max => Finset.range (D + 1)

private theorem stationaryIntegrandExpand {R : Type*} [CommRing R] [Algebra ℚ R]
    {r : ℕ} (D : ℕ) (S : Finset (ℕ →₀ ℕ)) (hs : ∀ a, a ∈ S ↔ pdeg a ≤ D)
    (T : Finset (NT r)) (b : (NT r) → R)
    (c q : ℚ) (ρ : R) (z : Rˣ) (NF : PowerSeries R) (N : ℤ) (P : PowerSeries R)
    (hb : ∀ k ≤ D, coeff k NF = ∑ t ∈ T, if ndeg t = k then b t else 0) :
    let zi := (↑(z⁻¹ : Rˣ) : R)
    let v := -ρ * zi - algebraMap ℚ R (q / 2)
    coeff D (weightedStationaryIntegrand c q ρ z NF N P) =
      ∑ p ∈ rr D, ∑ t ∈ T, ∑ i ∈ rr D, ∑ j ∈ rr D, ∑ d ∈ rr D, ∑ a ∈ S,
        if 2 * (p + ndeg t) + pdeg a + i + j + d = D then
          Polynomial.C (coeff p P * b t * algebraMap ℚ R c ^ (p + ndeg t) *
            (phaseProd zi a * ((algebraMap ℚ R ((-(N + ↑(p + ndeg t)) : ℤ) : ℚ)) ^ i *
              facInv i) * facInv j * (v ^ d * facInv d))) *
            Polynomial.X ^ (udeg a + i + j + d)
        else 0 := by
  intro zi v
  let g : PowerSeries (Polynomial R) := C (Polynomial.C (-zi)) *
    (mk fun k => if k = 0 then 0 else Polynomial.monomial (k + 2)
      (algebraMap ℚ R (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))))
  let A := subst g (exp (Polynomial R))
  let x : PowerSeries (Polynomial R) := C (Polynomial.C (algebraMap ℚ R c)) * X ^ 2 *
    rescale (-Polynomial.X) (exp (Polynomial R))
  have hx : constantCoeff x = 0 := by
    simp only [x, map_mul, map_pow, constantCoeff_X, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul]
  have hg : constantCoeff g = 0 := by
    rw [← coeff_zero_eq_constantCoeff]
    unfold g
    rw [coeff_C_mul, coeff_mk, ite_eq_left rfl, mul_zero]
  have he (k : ℕ) : coeff (k + 1) g = Polynomial.C (phaseScalar zi k) * Polynomial.X ^ (k + 3) := by
    unfold g
    rw [coeff_C_mul, coeff_mk, ite_eq_right (Nat.succ_ne_zero k),
      ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_neg, map_neg]
    ring
  have h (n : ℕ) (hn : n ≤ D) :
      coeff n A = ∑ a ∈ S, if pdeg a = n then
        Polynomial.C (phaseProd zi a) * Polynomial.X ^ udeg a else 0 := by
    rw [show A = subst g (exp (Polynomial R)) from rfl, stationaryExpCoeff g hg D S hs n hn]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [stationaryPhasePoly g (fun k => phaseScalar zi k) he a]
  rw [weightedStationaryIntegrand_eq]
  let B := A * linExp (algebraMap ℚ R (1 - q / 2 - (N : ℚ)) - ρ * zi)
  change coeff D (B * subst x (NF * P)) = _
  rw [subst_mul (HasSubst.of_constantCoeff_zero' hx), ← mul_assoc,
    coeff_mul_subst_eq_sum_range _ P hx]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_right_comm B, stationarySubst D T (fun t => ndeg t) b NF hb _ x hx,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_assoc B, ← pow_add, show B = A * linExp (algebraMap ℚ R (1 - q / 2 - (N : ℚ)) - ρ * zi) from rfl, stationarySplit A c q ρ zi N,
    coeff_C_mul, stationaryThreeLinear A D _ v _ S (fun a => phaseProd zi a) h]
  simp only [Algebra.smul_def, Polynomial.algebraMap_apply, show ∀ u : R, algebraMap R R u = u by intro u; rfl,
    Finset.mul_sum, mul_ite, mul_zero, map_mul, mul_assoc]

local notation "idx " N:max p:max t:max i:max j:max d:max a:max n:max =>
  (CenterStationaryIndex.mk (N + ↑(p : ℕ)) a (t).1 (t).2.1 (t).2.2.1 (t).2.2.2 i j d n)

/-- The degree and moment tests put every nonzero term in a finite product. -/
private theorem stationaryBoxSum {R : Type*} [CommRing R] [Algebra ℂ R]
    (r : ℕ) (j : Fin (r - 1)) (z : Rˣ) (roots : Fin r → R) (g : LaurentSeries R) (m : ℤ)
    (D K : ℕ) (hD : (D : ℤ) = 2 * m - 2 * g.order) (hK : 3 * D < K)
    (S : Finset (ℕ →₀ ℕ)) (hs : ∀ a, a ∈ S ↔ pdeg a ≤ D)
    (T : Finset (NT r)) (ht : ∀ t, t ∈ T ↔ ndeg t ≤ D)
    (y : R) :
    let F (x : CenterStationaryIndex r) :=
      centerStationaryTerm r j z roots m x * y * g.coeff x.inputPower
    ∑ᶠ x, F x =
      ∑ n ∈ Finset.range K, ∑ p ∈ rr D, ∑ t ∈ T, ∑ i ∈ rr D, ∑ l ∈ rr D,
        ∑ d ∈ rr D, ∑ a ∈ S, F (idx g.order p t i l d a n) := by
  classical
  intro F
  let U := Finset.range K ×ˢ rr D ×ˢ T ×ˢ rr D ×ˢ rr D ×ˢ rr D ×ˢ S
  let f : ℕ × ℕ × (NT r) × ℕ × ℕ × ℕ × (ℕ →₀ ℕ) → CenterStationaryIndex r :=
    fun ⟨n,p,t,i,l,d,a⟩ => idx g.order p t i l d a n
  have hinj : Function.Injective f := by
    rintro ⟨n,p,⟨x,b,s,w⟩,i,l,d,a⟩ ⟨n',p',⟨x',b',s',w'⟩,i',l',d',a'⟩ h
    simp only [f, CenterStationaryIndex.mk.injEq, add_right_inj, Nat.cast_inj] at h
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := h
    rfl
  have hsub : Function.support F ⊆ ↑(U.image f) := by
    rintro x (hx : F x ≠ 0)
    have hge : g.order ≤ x.inputPower :=
      le_of_not_gt fun h => right_ne_zero_of_mul hx (HahnSeries.coeff_eq_zero_of_lt_order h)
    have he : centerStationaryTerm r j z roots m x ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    rw [centerStationaryTerm_def] at he
    dsimp only at he
    split at he
    case isFalse => exact (he rfl).elim
    rename_i h
    let t : NT r := (x.logarithm, x.binomial, x.stirling, x.inverse)
    change 2 * (x.inputPower + ↑(ndeg t)) + ↑(pdeg x.phase) + ↑x.substitution +
      ↑x.jacobian + ↑x.divisor = 2 * m ∧ udeg x.phase + x.substitution + x.jacobian +
      x.divisor = 2 * x.moment at h
    have hu : udeg x.phase ≤ 3 * pdeg x.phase := by
      simp only [Finsupp.sum, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    let p := (x.inputPower - g.order).toNat
    have hp : g.order + ↑p = x.inputPower := by dsimp [p]; omega
    refine Finset.mem_image.mpr ⟨(x.moment,p,t,x.substitution,x.jacobian,x.divisor,x.phase),
      ?_, ?_⟩
    · simp only [U, Finset.mem_product, Finset.mem_range, hs, ht]
      omega
    · simp only [f, hp, t]
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image hinj.injOn]
  simp only [U, Finset.sum_product, f]

private theorem stationaryWeightPower {R : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra ℚ R] [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (N : ℤ) (k : ℕ) :
    algebraMap ℂ R ((1 - (r : ℂ)) ^ (N + k)) =
      algebraMap ℚ R ((1 - (r : ℚ)) ^ N) * algebraMap ℚ R (1 - (r : ℚ)) ^ k := by
  have h : (1 - (r : ℚ)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast
    (show (1 : ℕ) ≠ r by omega))
  rw [← map_pow, ← map_mul, ← zpow_natCast, ← zpow_add₀ h,
    IsScalarTower.algebraMap_apply ℚ ℂ R]
  congr 1
  rw [map_zpow₀, map_sub, map_one, map_natCast]

local notation "normalProd " R:max r:max z:max ε:max t:max =>
  (∏ a, ((t).1 a).prod fun k n =>
            (-(ε a) * ↑((z)⁻¹ : Rˣ) * (-(ε a)) ^ (k + 1) *
              algebraMap ℚ R (((-1 : ℚ) ^ (k + 2)) /
                (((k + 1 : ℕ) : ℚ) * (k + 2 : ℕ)))) ^ n *
              algebraMap ℚ R ((n.factorial : ℚ)⁻¹)) *
          (∏ a, algebraMap ℚ R (PowerSeries.coeff ((t).2.1 a)
              (PowerSeries.binomialSeries ℚ (-1 / 2 : ℚ))) *
            (-(ε a)) ^ (t).2.1 a) *
          (∏ a : Option (Fin r), algebraMap ℚ R (PowerSeries.coeff ((t).2.2.1 a)
              bernoulliStirlingStationaryExpansion) *
            (a.elim (z : R) (fun _ => -(z : R))) ^ (t).2.2.1 a) *
          (∏ a, algebraMap ℚ R (PowerSeries.coeff ((t).2.2.2 a)
              (PowerSeries.binomialSeries ℚ (-((t).2.2.1 (some a) : ℚ)))) *
            (-(ε a)) ^ (t).2.2.2 a)

/-- Compare one monomial after applying the Gaussian moment and cancelling the phase. -/
private theorem stationaryPoint {R : Type*} [CommRing R] [Algebra ℂ R] [Algebra ℚ R]
    [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Rˣ) (roots : Fin r → R)
    (g : LaurentSeries R) (m : ℤ) (D : ℕ) (hD : (D : ℤ) = 2 * m - 2 * g.order)
    (n p : ℕ) (t : NT r) (i l d : ℕ) (a : ℕ →₀ ℕ) :
    let zi := (↑(z⁻¹ : Rˣ) : R)
    let v := -(∑ a, roots a) * zi - algebraMap ℚ R (((r + 1 : ℕ) : ℚ) / 2)
    let c := 1 - (r : ℚ)
    let x := idx g.order p t i l d a n
    algebraMap ℚ R (c ^ g.order) *
      ((if 2 * (p + ndeg t) + pdeg a + i + l + d = D then
          Polynomial.C (coeff p g.powerSeriesPart * normalProd R r z roots t *
            algebraMap ℚ R c ^ (p + ndeg t) *
            (phaseProd zi a * ((algebraMap ℚ R ((-(g.order + ↑(p + ndeg t)) : ℤ) : ℚ)) ^ i *
              facInv i) * facInv l * (v ^ d * facInv d))) *
            Polynomial.X ^ (udeg a + i + l + d)
        else (0 : Polynomial R)).coeff (2 * n) *
          (Nat.doubleFactorial (2 * n - 1) : R) * (z : R) ^ n) =
      centerStationaryTerm r j z roots m x *
        algebraMap ℂ R (((1 - (r : ℂ)) * lambdaPhase r j) ^ m) * g.coeff x.inputPower := by
  intro zi v c x
  have hne : ((1 - (r : ℂ)) * lambdaPhase r j) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (show (1 : ℕ) ≠ r by omega)))
      (Complex.exp_ne_zero _)
  have hcancel : algebraMap ℂ R (((1 - (r : ℂ)) * lambdaPhase r j) ^ (-m)) *
      algebraMap ℂ R (((1 - (r : ℂ)) * lambdaPhase r j) ^ m) = 1 := by
    rw [← map_mul, ← zpow_add₀ hne]
    simp
  have hrat (q : ℚ) : algebraMap ℂ R (q : ℂ) = algebraMap ℚ R q := by
    rw [IsScalarTower.algebraMap_apply ℚ ℂ R]
    rfl
  have hdegree :
      2 * (g.order + ↑p + ↑(ndeg t)) + ↑(pdeg a) + ↑i + ↑l + ↑d = 2 * m ↔
        2 * (p + ndeg t) + pdeg a + i + l + d = D := by omega
  have hpower : g.order + ↑p + ↑(ndeg t) = g.order + ↑(p + ndeg t) := by omega
  rw [centerStationaryTerm_def]
  dsimp only [x]
  simp only [hdegree]
  by_cases hd : 2 * (p + ndeg t) + pdeg a + i + l + d = D
  · simp only [hd, true_and, ↓reduceIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hu : udeg a + i + l + d = 2 * n
    · simp only [hu, ↓reduceIte, mul_one, formalGaussianStationaryMoments_coeff,
        coeff_monomial, hrat, hpower, stationaryWeightPower r hr,
        LaurentSeries.powerSeriesPart_coeff]
      have hsub (u : ℤ) : algebraMap ℚ R ((u : ℚ) ^ i / (i.factorial : ℚ)) =
          algebraMap ℚ R (u : ℚ) ^ i * facInv i := by rw [div_eq_mul_inv, map_mul, map_pow]
      rw [mul_assoc _ (algebraMap ℂ R (((1 - (r : ℂ)) * lambdaPhase r j) ^ (-m))),
        hcancel, mul_one, hsub]
      dsimp only [zi, v, c]
      ac_rfl
    · simp only [hu, Ne.symm hu, ↓reduceIte, mul_zero, zero_mul]
  · simp only [hd, false_and, ↓reduceIte, Polynomial.coeff_zero, mul_zero, zero_mul]

/-- Polynomial-level moment expansion: the coefficient at `m` of the ramified
Gaussian coefficient series over formal roots is the finsum of stationary
terms times the input coefficients. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.center_stationary_prescription.finite_coefficient_support.v1.child1_coeff_moment"]
theorem centerStationaryRamifiedCoefficientFinsum
    {E : Type*} [CommRing E] [Algebra ℂ E] [Algebra ℚ E] [IsScalarTower ℚ ℂ E]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) (z : Eˣ) (g : LaurentSeries E) (m : ℤ) :
    (iritaniCenterRamifiedGaussianCoefficient r hr j
        (Units.map MvPolynomial.C.toMonoidHom z) MvPolynomial.X
        (g.map MvPolynomial.C)).coeff m =
      ∑ᶠ i : CenterStationaryIndex r,
        centerStationaryTerm r j (Units.map MvPolynomial.C.toMonoidHom z)
          MvPolynomial.X m i * MvPolynomial.C (g.coeff i.inputPower) := by
  have hc : (∑ i : Option (Fin r),
      (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ≠ 0 := by
    have hr1 : (r : ℚ) ≠ 1 := by exact_mod_cast (show r ≠ 1 by omega)
    simp [Fintype.sum_option]
    exact fun h => hr1 (by linarith)
  have h1 := iritaniCenterRamifiedGaussianCoefficient_coeff r hr j
    (Units.map MvPolynomial.C.toMonoidHom z) MvPolynomial.X (g.map MvPolynomial.C) m
  have h2 := iritaniCenterFormalGaussianPrescription_eq r hr
    (Units.map MvPolynomial.C.toMonoidHom z) MvPolynomial.X 1 (g.map MvPolynomial.C) hc
  -- Normalize the Laurent input and compute the even Gaussian coefficient before rescaling.
  have centerStationaryWeightedCoefficientFinsum {R : Type _} [CommRing R]
      [Algebra ℂ R] [Algebra ℚ R] [IsScalarTower ℚ ℂ R] (r : ℕ) (hr : 2 ≤ r)
      (j : Fin (r - 1)) (z : Rˣ) (roots : Fin r → R) (g : LaurentSeries R) (m : ℤ)
      (hc : (∑ i : Option (Fin r),
        (((fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) i : ℚˣ) : ℚ)) ≠ 0) :
      (weightedStationaryGaussianSeries
          (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
          (fun i : Option (Fin r) => i.elim 0 roots) hc z g).coeff (2 * m) =
        ∑ᶠ i : CenterStationaryIndex r,
          centerStationaryTerm r j z roots m i *
            algebraMap ℂ R (((1 - (r : ℂ)) * lambdaPhase r j) ^ m) *
            g.coeff i.inputPower := by
    classical
    set w : Option (Fin r) → ℚˣ := fun i => i.elim 1 (fun _ => -1)
    set ε : Option (Fin r) → R := fun i => i.elim 0 roots
    set cℚ : ℚ := ∑ i : Option (Fin r), (w i : ℚ)
    have hcℚ : cℚ = 1 - (r : ℚ) := by
      simp [cℚ, w, Fintype.sum_option]
      ring
    set N := g.order with hN
    set P := g.powerSeriesPart with hP
    have hf : g = HahnSeries.single N 1 * HahnSeries.ofPowerSeries ℤ R P :=
      (LaurentSeries.single_order_mul_powerSeriesPart g).symm
    set NF := weightedStationaryNormalFactor w ε z
    let K : ℕ → R := fun k =>
      msum (z : R) (PowerSeries.coeff k
        (weightedStationaryIntegrand cℚ ((Fintype.card (Option (Fin r)) : ℕ) : ℚ)
          (∑ i, ε i) z NF N P))
    have hseries :
        weightedStationaryGaussianSeries w ε hc z g =
          HahnSeries.single (2 * N) (algebraMap ℚ R (cℚ ^ N)) *
            HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk K) := by
      have h0 :
          weightedStationaryGaussianSeries w ε hc z g =
            HahnSeries.single (2 * N) (algebraMap ℚ R ((∑ i, (w i : ℚ)) ^ N)) *
              HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun k =>
                msum (z : R) (PowerSeries.coeff k
                  (weightedStationaryIntegrand (∑ i, (w i : ℚ))
                    ((Fintype.card (Option (Fin r)) : ℕ) : ℚ)
                    (∑ i, ε i) z (weightedStationaryNormalFactor w ε z) N P))) := by
        simp only [weightedStationaryIntegrand_eq, weightedStationaryNormalFactor_eq]
        exact weightedStationaryGaussianSeries_normalizationIndependence w ε hc z g N P hf
      simpa [cℚ, NF, K] using h0
    have hextract := coeff_single_mul_ofPowerSeries (2 * N)
      (algebraMap ℚ R (cℚ ^ N)) (PowerSeries.mk K) (2 * m)
    rw [hseries, hextract]
    by_cases hlt : 2 * m - 2 * N < 0
    · simp only [hlt, ↓reduceIte]
      have hlt' : 2 * m < 2 * g.order := by
        simpa [hN, sub_lt_zero] using hlt
      exact (centerStationaryWeightedFinsum_eq_zero_of_lt_order r j z roots g m hlt').symm
    · simp only [hlt, ↓reduceIte]
      rw [PowerSeries.coeff_mk]
      -- Nonnegative residual degree: expand integrand, apply moments, match terms.
      let D := (2 * m - 2 * N).natAbs
      have hD : (D : ℤ) = 2 * m - 2 * g.order := by dsimp [D]; omega
      let S := (rr D).biUnion fun n =>
        (Finset.range D).weightedFinsuppAntidiag Nat.succPNat n
      have hs (a : ℕ →₀ ℕ) : a ∈ S ↔ pdeg a ≤ D := by
        unfold S
        rw [Finset.mem_biUnion]
        constructor
        · rintro ⟨n, hn, ha⟩
          have h := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
          exact ((stationaryAntidiag D n h a).mp ha).le.trans h
        · intro h
          exact ⟨_, Finset.mem_range.mpr (Nat.lt_succ_of_le h), (stationaryAntidiag D _ h a).mpr rfl⟩
      let T := (stationaryNormalFinite r D S hs).toFinset
      have ht (t : NT r) : t ∈ T ↔ ndeg t ≤ D := Set.Finite.mem_toFinset _
      let b : (NT r) → R := fun t => normalProd R r z roots t
      have hb (k : ℕ) (hk : k ≤ D) :
          coeff k NF = ∑ t ∈ T, if ndeg t = k then b t else 0 := by
        rw [show NF = weightedStationaryNormalFactor w ε z from rfl,
          centerStationaryNormalFactorCoeffFinsum r z roots k]
        refine finsum_eq_sum_of_support_subset _ fun t h => (ht t).mpr ?_
        rw [Function.mem_support] at h
        split at h
        · omega
        · exact (h rfl).elim
      have he : ∑ i, ε i = ∑ i, roots i := by simp [ε, Fintype.sum_option]
      let Q := weightedStationaryIntegrand (1 - (r : ℚ)) ((r + 1 : ℕ) : ℚ)
        (∑ i, roots i) z NF g.order g.powerSeriesPart
      let L := (coeff D Q).natDegree / 2 + 1 + (3 * D + 1)
      change algebraMap ℚ R (cℚ ^ N) * K D = _
      dsimp only [K]
      rw [hcℚ, Fintype.card_option, Fintype.card_fin, he, hN, hP]
      rw [formalGaussianStationaryMoments_sum_eq (z : R) (coeff D Q) L (by dsimp [L]; omega),
        stationaryBoxSum r j z roots g m D L hD (by dsimp [L]; omega) S hs T ht,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hpoly := stationaryIntegrandExpand D S hs T b (1 - (r : ℚ)) ((r + 1 : ℕ) : ℚ)
        (∑ i, roots i) z NF g.order g.powerSeriesPart hb
      dsimp only at hpoly
      unfold Q
      rw [hpoly]
      simp only [Polynomial.finsetSum_coeff, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
            stationaryPoint r hr j z roots g m D hD n p t i l d a
  have h3 := centerStationaryWeightedCoefficientFinsum r hr j
    (Units.map MvPolynomial.C.toMonoidHom z) MvPolynomial.X (g.map MvPolynomial.C) m hc
  rw [h1, h2, one_mul, h3]
  simp only [HahnSeries.map_coeff]
  set a : MvPolynomial (Fin r) E := algebraMap ℂ (MvPolynomial (Fin r) E)
    (((1 - (r : ℂ)) *
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambdaPhase
        r j) ^ (-m)) with ha
  have hne : ((1 - (r : ℂ)) *
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambdaPhase
        r j) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (show r ≠ 1 by omega) :
      (r : ℂ) ≠ 1).symm) (Complex.exp_ne_zero _)
  have hcancel :
      algebraMap ℂ (MvPolynomial (Fin r) E)
          (((1 - (r : ℂ)) *
            HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambdaPhase
              r j) ^ (-m)) *
        algebraMap ℂ (MvPolynomial (Fin r) E)
          (((1 - (r : ℂ)) *
            HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambdaPhase
              r j) ^ m) = 1 := by
    rw [← map_mul, ← zpow_add₀ hne]
    simp
  have hcancel' : a * algebraMap ℂ (MvPolynomial (Fin r) E)
      (((1 - (r : ℂ)) *
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambdaPhase
          r j) ^ m) = 1 := by
    rw [ha]
    exact hcancel
  let φ : MvPolynomial (Fin r) E →+ MvPolynomial (Fin r) E :=
    { toFun := fun x => a * x, map_zero' := mul_zero a,
      map_add' := fun x y => mul_add a x y }
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h1xy : a * x = a * y := hxy
    have h0 : (((1 - (r : ℂ)) *
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambdaPhase
          r j) ^ (-m)) • (x - y) = 0 := by
      rw [Algebra.smul_def, ← ha, mul_sub, h1xy, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left (zpow_ne_zero (-m) hne))
  calc a * _ = φ _ := rfl
    _ = _ := AddMonoidHom.map_finsum_of_injective φ hinj _
    _ = _ := finsum_congr fun i => by
        show a * (centerStationaryTerm r j (Units.map MvPolynomial.C.toMonoidHom z)
            MvPolynomial.X m i *
          algebraMap ℂ (MvPolynomial (Fin r) E)
            (((1 - (r : ℂ)) *
              HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambdaPhase
                r j) ^ m) * MvPolynomial.C (g.coeff i.inputPower)) =
          centerStationaryTerm r j (Units.map MvPolynomial.C.toMonoidHom z)
            MvPolynomial.X m i * MvPolynomial.C (g.coeff i.inputPower)
        rw [show a * (centerStationaryTerm r j
              (Units.map MvPolynomial.C.toMonoidHom z) MvPolynomial.X m i *
            algebraMap ℂ (MvPolynomial (Fin r) E)
              (((1 - (r : ℂ)) *
                HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambdaPhase
                  r j) ^ m) * MvPolynomial.C (g.coeff i.inputPower)) =
          (a * algebraMap ℂ (MvPolynomial (Fin r) E)
            (((1 - (r : ℂ)) *
              HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambdaPhase
                r j) ^ m)) *
            (centerStationaryTerm r j (Units.map MvPolynomial.C.toMonoidHom z)
              MvPolynomial.X m i * MvPolynomial.C (g.coeff i.inputPower)) from by ring,
          hcancel', one_mul]
end HodgeAtoms
