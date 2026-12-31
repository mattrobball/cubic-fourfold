module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.LinearMap.End
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport

public noncomputable section

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒜" => PowerSeries (LaurentSeries ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- If `Q` solves the logarithmic connection equation with nilpotent constant matrix `cupMat`
and potential `P = χ • pot`, and its bulk derivative satisfies the compatibility equation with
`pot`, then for every loop degree `d` and every bulk monomial `m` the coefficients of `Q` as a
power series in `X = 1/z` eventually vanish, and at power zero `Q` has the identity's
coefficients. -/
theorem connectionSolution_support
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (he : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ C : ℝ, {d : D | e d ≤ C}.Finite)
    (cupMat : Matrix K K ℂ) (hNil : ∃ s : ℕ, cupMat ^ s = 0)
    (χ : D → ℂ) (hχ0 : χ 0 = 0) (hχ : ∀ d, d ≠ 0 → χ d ≠ 0)
    (Q pot P : Matrix K K (𝒮(p, e, 𝒜))) :
    let R := 𝒮(p, e, 𝒜)
    let c : R → D → (K →₀ ℕ) → ℕ → LaurentSeries ℂ := fun a d m n =>
      PowerSeries.coeff n ((a.coeff d).coeff m)
    let one := (1 : Matrix K K R)
    let cup : Matrix K K R := Matrix.of fun i j =>
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id 𝒜 𝒜)
          (PowerSeries.C (HahnSeries.C (cupMat i j))))
    let pd : K → R → R := fun l a =>
      { coeff := fun d => TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id 𝒜 𝒜) l (a.coeff d)
        finite_lt := fun C => (a.finite_lt C).subset fun d hd => by
          refine ⟨?_, hd.2⟩
          intro h0
          exact hd.1 (by rw [h0]; exact map_zero _) }
    (∀ i j n, c (Q i j) 0 0 n = c (one i j) 0 0 n) →
    (∀ i j d m n, 0 < n → c (pot i j) d m n = 0) →
    (∀ i j d m n, c (P i j) d m n = χ d • c (pot i j) d m n) →
    (∀ i j d m, χ d • c (Q i j) d m 0 = 0) →
    (∀ i j d m n, χ d • c (Q i j) d m (n + 1) =
      c ((Q * cup - cup * Q) i j) d m n + c ((Q * P) i j) d m n) →
    (∀ l i j m n, c (pd l (Q i j)) 0 m 0 = 0 ∧
      c (pd l (Q i j)) 0 m (n + 1) =
        c ((Q * pot.map (pd l)) i j) 0 m n) →
    (∀ d m, ∃ n0 : ℕ, ∀ i j n, n0 ≤ n → c (Q i j) d m n = 0) ∧
    (∀ i j d m, c (Q i j) d m 0 = c (one i j) d m 0) := by
  classical
  intro R c one cup pd h0 hpot hP hlog0 hlog hbulk
  let signu : K → (K →₀ ℕ) → ℤˣ := fun l m' =>
    (-1 : ℤˣ) ^ TauCeti.koszulExponent p m' (Finsupp.single l 1)
  have hc_add (a b : R) (d : D) (m : K →₀ ℕ) (n : ℕ) :
      c (a + b) d m n = c a d m n + c b d m n := by
    dsimp only [c]
    rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add, map_add]
  have hc_sub (a b : R) (d : D) (m : K →₀ ℕ) (n : ℕ) :
      c (a - b) d m n = c a d m n - c b d m n := by
    dsimp only [c]
    rw [TauCeti.NovikovSeries.coeff_sub, TauCeti.SuperMvPowerSeries.coeff_sub, map_sub]
  have hc_sum {ι : Type} (s : Finset ι) (f : ι → R) (d : D) (m : K →₀ ℕ) (n : ℕ) :
      c (∑ i ∈ s, f i) d m n = ∑ i ∈ s, c (f i) d m n := by
    dsimp only [c]
    rw [TauCeti.NovikovSeries.coeff_sum, HodgeAtoms.superCoeff_sum, map_sum]
  have hcoeff_one_R (d : D) (m : K →₀ ℕ) (n : ℕ) :
      c (1 : R) d m n =
        if d = 0 ∧ m = 0 ∧ n = 0 then (1 : LaurentSeries ℂ) else 0 := by
    dsimp only [c]
    rw [TauCeti.NovikovSeries.coeff_one]
    by_cases hd : d = 0
    · rw [if_pos hd]
      rw [TauCeti.SuperMvPowerSeries.coeff_one]
      by_cases hm : m = 0
      · rw [if_pos hm]
        rw [PowerSeries.coeff_one]
        by_cases hn : n = 0
        · subst hn
          simp [hd, hm]
        · rw [if_neg hn]
          simp [hd, hm, hn]
      · rw [if_neg hm]
        simp [hd, hm]
    · rw [if_neg hd]
      simp [hd]
  have hcoeff_one (i j : K) (d : D) (m : K →₀ ℕ) (n : ℕ) :
      c (one i j) d m n =
        if i = j ∧ d = 0 ∧ m = 0 ∧ n = 0 then (1 : LaurentSeries ℂ) else 0 := by
    dsimp only [one]
    rw [Matrix.one_apply]
    by_cases hij : i = j
    · rw [if_pos hij]
      rw [hcoeff_one_R]
      by_cases hc : d = 0 ∧ m = 0 ∧ n = 0
      · rw [if_pos hc, if_pos ⟨hij, hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc ⟨h.2.1, h.2.2.1, h.2.2.2⟩)]
    · rw [if_neg hij, if_neg (fun h => hij h.1)]
      dsimp only [c]
      simp [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero]
  have hcup_orig : cup.map (fun a : R =>
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id 𝒜 𝒜) ((a.coeff 0).coeff 0))) = cup := by
    ext i j : 2
    simp only [Matrix.map_apply, Matrix.of_apply, cup]
    rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C]
  have hcup_entry (a b : K) :
      ((cup a b).coeff 0).coeff 0 =
        PowerSeries.C (HahnSeries.C (cupMat a b)) := by
    simp only [Matrix.of_apply, cup]
    rw [TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C]
  have hcoeff_mul_C_A (φ : 𝒜) (a : LaurentSeries ℂ) (n : ℕ) :
      PowerSeries.coeff n (φ * PowerSeries.C a) = PowerSeries.coeff n φ * a := by
    rw [mul_comm φ (PowerSeries.C a), PowerSeries.coeff_C_mul]
    exact mul_comm a _
  have hcup_mul_coeff (i j : K) (d : D) (m : K →₀ ℕ) (n : ℕ) :
      c ((cup * Q) i j) d m n =
        ∑ l : K, HahnSeries.C (cupMat i l) * c (Q l j) d m n := by
    have h := (HodgeAtoms.const_matrix_mul_coeff p e cup Q hcup_orig i j d m).1
    dsimp only [c]
    rw [h, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hcup_entry i l, PowerSeries.coeff_C_mul]
  have hQ_mul_cup_coeff (i j : K) (d : D) (m : K →₀ ℕ) (n : ℕ) :
      c ((Q * cup) i j) d m n =
        ∑ l : K, c (Q i l) d m n * HahnSeries.C (cupMat l j) := by
    have h := (HodgeAtoms.const_matrix_mul_coeff p e cup Q hcup_orig i j d m).2
    dsimp only [c]
    rw [h, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hcup_entry l j, hcoeff_mul_C_A]
  let cupL : Matrix K K (LaurentSeries ℂ) := Matrix.of fun i j => HahnSeries.C (cupMat i j)
  have hcomm_entry (i j : K) (d : D) (m : K →₀ ℕ) (n : ℕ) :
      c ((Q * cup - cup * Q) i j) d m n =
        ((Matrix.of fun i j => c (Q i j) d m n) * cupL -
          cupL * Matrix.of fun i j => c (Q i j) d m n) i j := by
    rw [Matrix.sub_apply, hc_sub, hQ_mul_cup_coeff, hcup_mul_coeff]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, cupL]
  have hcoeff_units_smul (u : ℤˣ) (z : 𝒜) (n : ℕ) :
      PowerSeries.coeff n (u • z) = (u : ℤ) • PowerSeries.coeff n z := by
    rw [Units.smul_def]
    exact map_zsmul (PowerSeries.coeff n) (u : ℤ) z
  have hnat_const (r : ℕ) :
      ((r : 𝒜) + 1) = PowerSeries.C (HahnSeries.C ((r : ℂ) + 1)) := by
    have h1 : ((r : ℕ) : 𝒜) = PowerSeries.C ((r : ℕ) : LaurentSeries ℂ) :=
      (map_natCast (PowerSeries.C : LaurentSeries ℂ →+* 𝒜) r).symm
    have h2 : ((r : ℕ) : LaurentSeries ℂ) = HahnSeries.C ((r : ℕ) : ℂ) :=
      (map_natCast (HahnSeries.C : ℂ →+* LaurentSeries ℂ) r).symm
    rw [h1, h2]
    simp only [map_add, map_one]
  have hint_const (z : ℤ) :
      ((z : 𝒜)) = PowerSeries.C (HahnSeries.C (z : ℂ)) := by
    have h1 : ((z : ℤ) : 𝒜) = PowerSeries.C ((z : ℤ) : LaurentSeries ℂ) :=
      (map_intCast (PowerSeries.C : LaurentSeries ℂ →+* 𝒜) z).symm
    have h2 : ((z : ℤ) : LaurentSeries ℂ) = HahnSeries.C ((z : ℤ) : ℂ) :=
      (map_intCast (HahnSeries.C : ℂ →+* LaurentSeries ℂ) z).symm
    rw [h1, h2]
  have hpd_coeff_scalar (r : ℕ) (u : ℤˣ) (a : 𝒜) (n : ℕ) :
      PowerSeries.coeff n ((((r : 𝒜) + 1) * (u • a))) =
        ((((r : ℂ) + 1) * ((u : ℤ) : ℂ)) • PowerSeries.coeff n a) := by
    have hu1 : u • a = ((u : ℤ) : 𝒜) * a := by
      rw [Units.smul_def, zsmul_eq_mul]
    rw [hu1, hnat_const r, hint_const (u : ℤ)]
    rw [← mul_assoc, ← map_mul, ← map_mul]
    rw [PowerSeries.coeff_C_mul, HahnSeries.C_mul_eq_smul]
  have hpd_coeff (l : K) (a : R) (d : D) (m' : K →₀ ℕ) (n : ℕ) :
      c (pd l a) d m' n =
        ((((m' l : ℂ) + 1) * ((signu l m' : ℤ) : ℂ)) •
          c a d (m' + Finsupp.single l 1) n) := by
    dsimp only [c, pd]
    rw [TauCeti.SuperMvPowerSeries.coeff_pderiv]
    exact hpd_coeff_scalar (m' l) (signu l m')
      ((a.coeff d).coeff (m' + Finsupp.single l 1)) n
  have hsign_ne (u : ℤˣ) : ((u : ℤ) : ℂ) ≠ 0 := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num
  have hscalar_ne (r : ℕ) (u : ℤˣ) :
      (((r : ℂ) + 1) * ((u : ℤ) : ℂ)) ≠ 0 := by
    have hr : ((r : ℂ) + 1) ≠ 0 := by
      have hrc : ((r : ℂ) + 1) = ((r + 1 : ℕ) : ℂ) := by norm_num
      rw [hrc]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    exact mul_ne_zero hr (hsign_ne u)
  have hscalar_zero {z : LaurentSeries ℂ} {r : ℕ} {u : ℤˣ}
      (h : (((r : ℂ) + 1) * ((u : ℤ) : ℂ)) • z = 0) : z = 0 := by
    let c : ℂ := ((r : ℂ) + 1) * ((u : ℤ) : ℂ)
    change c • z = 0 at h
    have hc : c ≠ 0 := hscalar_ne r u
    have h1 := congrArg (fun w : LaurentSeries ℂ => c⁻¹ • w) h
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul, smul_zero] at h1
    exact h1
  have hL_zero_smul (z : LaurentSeries ℂ) : (0 : ℂ) • z = 0 := by
    apply HahnSeries.ext
    funext k
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_zero]
    simp
  have hL_smul_zero (a : ℂ) (z : LaurentSeries ℂ) (hz : z = 0) : a • z = 0 := by
    rw [hz]
    apply HahnSeries.ext
    funext k
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_zero]
    simp
  have hMat_smul_zero (a : ℂ) (M : Matrix K K (LaurentSeries ℂ)) (hM : M = 0) :
      a • M = 0 := by
    rw [hM]
    apply Matrix.ext
    intro i j
    rw [Matrix.zero_apply, Matrix.smul_apply]
    exact hL_smul_zero a _ rfl
  have hsmul_eq_zero_of_ne {a : ℂ} (ha : a ≠ 0) {z : LaurentSeries ℂ}
      (h : a • z = 0) : z = 0 := by
    have h1 := congrArg (fun w : LaurentSeries ℂ => a⁻¹ • w) h
    rw [smul_smul, inv_mul_cancel₀ ha, one_smul] at h1
    rw [hL_smul_zero a⁻¹ 0 rfl] at h1
    exact h1
  have he_nonneg (d : D) : 0 ≤ e d := by
    rcases eq_or_ne d 0 with rfl | hd
    · rw [map_zero]
    · exact (he d hd).le
  have henergy_lt {d1 d2 d : D} (hsum : d1 + d2 = d) (hd2 : d2 ≠ 0) : e d1 < e d := by
    have heq : e d1 + e d2 = e d := by
      have hh := map_add e d1 d2
      rw [hsum] at hh
      exact hh.symm
    have hpos : 0 < e d2 := he d2 hd2
    linarith
  have hsum_degree_le {m1 m2 m' : K →₀ ℕ} (h : m1 + m2 = m') :
      Finsupp.degree m1 ≤ Finsupp.degree m' := by
    have hd := congrArg Finsupp.degree h
    rw [map_add] at hd
    omega
  have hfin_lt : ∀ C : ℝ, {d : D | e d < C}.Finite := by
    intro C
    refine (hfin C).subset ?_
    intro d hd
    change e d < C at hd
    change e d ≤ C
    exact le_of_lt hd
  let hsplit : D → Finset (D × D) := fun d =>
    (HodgeAtoms.finite_add_eq_of_energy he hfin_lt d).toFinset
  have hsplit_mem (d : D) (q : D × D) :
      q ∈ hsplit d ↔ q.1 + q.2 = d := by
    dsimp only [hsplit]
    rw [Set.Finite.mem_toFinset]
    rfl
  have hP_loop0 (i j : K) : (P i j).coeff 0 = 0 := by
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    apply PowerSeries.ext
    intro n
    have h := hP i j 0 m n
    have hzsm : (0 : ℂ) • c (pot i j) 0 m n = 0 := hL_zero_smul _
    have hzero : c (P i j) 0 m n = 0 := by
      rw [hP i j 0 m n, hχ0, hzsm]
    simpa [c] using hzero
  have hP_pow (i j : K) (d : D) (m : K →₀ ℕ) (n : ℕ) (hn : 0 < n) :
      c (P i j) d m n = 0 := by
    rw [hP i j d m n, hpot i j d m n hn, smul_zero]
  have hpot_pd_pow (l : K) (i j : K) (d : D) (m : K →₀ ℕ) (n : ℕ) (hn : 0 < n) :
      c (pd l (pot i j)) d m n = 0 := by
    rw [hpd_coeff l (pot i j) d m n]
    rw [hpot i j d (m + Finsupp.single l 1) n hn, smul_zero]
  have hcoeff_mul_entry (x y : R) (d : D) (m : K →₀ ℕ) (n : ℕ)
      (hm : TauCeti.OddSquarefree p m) :
      c (x * y) d m n =
        ∑ q ∈ hsplit d, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
          PowerSeries.coeff n
            (((-1 : ℤˣ) ^ TauCeti.koszulExponent p r.1 r.2) •
              (((x.coeff q.1).coeff r.1) * ((y.coeff q.2).coeff r.2))) := by
    dsimp only [c]
    rw [HodgeAtoms.novikovSuper_coeff_mul x y d (hsplit d) (hsplit_mem d) hm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_sum]
  have hcoeff_mul_pow_zero (A B : 𝒜) (n N : ℕ)
      (hA : ∀ k : ℕ, N ≤ k → PowerSeries.coeff k A = 0)
      (hB : ∀ k : ℕ, 0 < k → PowerSeries.coeff k B = 0)
      (hn : N ≤ n) :
      PowerSeries.coeff n (A * B) = 0 := by
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro r hr
    have hrs : r.1 + r.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
    by_cases h2 : r.2 = 0
    · have h1 : r.1 = n := by omega
      rw [h1, hA n hn, zero_mul]
    · rw [hB r.2 (Nat.pos_of_ne_zero h2), mul_zero]
  have hcoeff_units_mul_zero (u : ℤˣ) (A B : 𝒜) (n N : ℕ)
      (hA : ∀ k : ℕ, N ≤ k → PowerSeries.coeff k A = 0)
      (hB : ∀ k : ℕ, 0 < k → PowerSeries.coeff k B = 0)
      (hn : N ≤ n) :
      PowerSeries.coeff n (u • (A * B)) = 0 := by
    rw [hcoeff_units_smul]
    rw [hcoeff_mul_pow_zero A B n N hA hB hn, smul_zero]
  have hproduct_van (x y : R) (d : D) (m : K →₀ ℕ)
      (hy0 : y.coeff 0 = 0)
      (hyPow : ∀ d2 m2 n2, 0 < n2 → c y d2 m2 n2 = 0)
      (hX : ∀ d1 : D, e d1 < e d → ∀ m1 : K →₀ ℕ,
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c x d1 m1 n = 0) :
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c (x * y) d m n = 0 := by
    classical
    by_cases hm : TauCeti.OddSquarefree p m
    · let T : Finset ((D × D) × ((K →₀ ℕ) × (K →₀ ℕ))) :=
        (hsplit d).product (Finset.HasAntidiagonal.antidiagonal m)
      let th : ((D × D) × ((K →₀ ℕ) × (K →₀ ℕ))) → ℕ := fun qr =>
        if hqr : qr ∈ T then
          if hq2 : qr.1.2 = 0 then 0 else
            (hX qr.1.1 (henergy_lt ((hsplit_mem d qr.1).mp (Finset.mem_product.mp hqr).1) hq2)
              qr.2.1).choose
        else 0
      refine ⟨T.sup th, ?_⟩
      intro n hn
      rw [hcoeff_mul_entry x y d m n hm]
      apply Finset.sum_eq_zero
      intro q hq
      apply Finset.sum_eq_zero
      intro r hr
      by_cases hq2 : q.2 = 0
      · have hycoeff : (y.coeff q.2).coeff r.2 = 0 := by
          rw [hq2, hy0]
          simp
        rw [hycoeff, mul_zero, hcoeff_units_smul]
        simp
      · have hqr : (q, r) ∈ T := Finset.mem_product.mpr ⟨hq, hr⟩
        have hlt : e q.1 < e d :=
          henergy_lt ((hsplit_mem d q).mp hq) hq2
        have hle : th (q, r) ≤ T.sup th := Finset.le_sup (f := th) hqr
        have hth_eq : th (q, r) = (hX q.1 hlt r.1).choose := by
          dsimp only [th]
          rw [dif_pos hqr, dif_neg hq2]
        have hchoose_le : (hX q.1 hlt r.1).choose ≤ T.sup th := by
          simpa [hth_eq] using hle
        have hA : ∀ k : ℕ, T.sup th ≤ k →
            PowerSeries.coeff k ((x.coeff q.1).coeff r.1) = 0 := by
          intro k hk
          exact (hX q.1 hlt r.1).choose_spec k (le_trans hchoose_le hk)
        have hB : ∀ k : ℕ, 0 < k →
            PowerSeries.coeff k ((y.coeff q.2).coeff r.2) = 0 :=
          fun k hk => hyPow q.2 r.2 k hk
        exact hcoeff_units_mul_zero
          ((-1 : ℤˣ) ^ TauCeti.koszulExponent p r.1 r.2)
          ((x.coeff q.1).coeff r.1) ((y.coeff q.2).coeff r.2)
          n (T.sup th) hA hB hn
    · refine ⟨0, ?_⟩
      intro n _
      dsimp only [c]
      rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm]
      simp
  have hproduct_loop_zero (x y : R) (m' : K →₀ ℕ) (Dmax : ℕ)
      (hdegm : Finsupp.degree m' < Dmax)
      (hX0 : ∀ m1 : K →₀ ℕ, Finsupp.degree m1 < Dmax →
        ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c x 0 m1 n = 0)
      (hyPow : ∀ d2 m2 n2, 0 < n2 → c y d2 m2 n2 = 0) :
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c (x * y) 0 m' n = 0 := by
    classical
    by_cases hm : TauCeti.OddSquarefree p m'
    · let T : Finset ((D × D) × ((K →₀ ℕ) × (K →₀ ℕ))) :=
        (hsplit 0).product (Finset.HasAntidiagonal.antidiagonal m')
      let th : ((D × D) × ((K →₀ ℕ) × (K →₀ ℕ))) → ℕ := fun qr =>
        if hqr : qr ∈ T then
          (hX0 qr.2.1 (by
            have hr : qr.2 ∈ Finset.HasAntidiagonal.antidiagonal m' := (Finset.mem_product.mp hqr).2
            exact lt_of_le_of_lt (hsum_degree_le (Finset.HasAntidiagonal.mem_antidiagonal.mp hr)) hdegm)).choose
        else 0
      refine ⟨T.sup th, ?_⟩
      intro n hn
      rw [hcoeff_mul_entry x y 0 m' n hm]
      apply Finset.sum_eq_zero
      intro q hq
      apply Finset.sum_eq_zero
      intro r hr
      have hqsum : q.1 + q.2 = 0 := (hsplit_mem 0 q).mp hq
      have hq1 : q.1 = 0 := by
        by_contra hne
        have hpos : 0 < e q.1 := he q.1 hne
        have hnonneg : 0 ≤ e q.2 := he_nonneg q.2
        have heq : e q.1 + e q.2 = 0 := by
          have hh := map_add e q.1 q.2
          rw [hqsum, map_zero] at hh
          exact hh.symm
        linarith
      have hqr : (q, r) ∈ T := Finset.mem_product.mpr ⟨hq, hr⟩
      have hdeg_r : Finsupp.degree r.1 < Dmax :=
        lt_of_le_of_lt (hsum_degree_le (Finset.HasAntidiagonal.mem_antidiagonal.mp hr)) hdegm
      have hle : th (q, r) ≤ T.sup th := Finset.le_sup (f := th) hqr
      have hth_eq : th (q, r) = (hX0 r.1 hdeg_r).choose := by
        dsimp only [th]
        rw [dif_pos hqr]
      have hchoose_le : (hX0 r.1 hdeg_r).choose ≤ T.sup th := by
        simpa [hth_eq] using hle
      have hA : ∀ k : ℕ, T.sup th ≤ k →
          PowerSeries.coeff k ((x.coeff q.1).coeff r.1) = 0 := by
        intro k hk
        rw [hq1]
        exact (hX0 r.1 hdeg_r).choose_spec k (le_trans hchoose_le hk)
      have hB : ∀ k : ℕ, 0 < k →
          PowerSeries.coeff k ((y.coeff q.2).coeff r.2) = 0 :=
        fun k hk => hyPow q.2 r.2 k hk
      exact hcoeff_units_mul_zero
        ((-1 : ℤˣ) ^ TauCeti.koszulExponent p r.1 r.2)
        ((x.coeff q.1).coeff r.1) ((y.coeff q.2).coeff r.2)
        n (T.sup th) hA hB hn
    · refine ⟨0, ?_⟩
      intro n _
      dsimp only [c]
      rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm]
      simp
  have hmat_mul_coeff (A B : Matrix K K R) (i j : K) (d : D) (m : K →₀ ℕ) (n : ℕ) :
      c ((A * B) i j) d m n = ∑ l : K, c (A i l * B l j) d m n := by
    rw [Matrix.mul_apply]
    simpa using hc_sum (Finset.univ : Finset K) (fun l => A i l * B l j) d m n
  have hmat_prod_van (A B : Matrix K K R) (d : D) (m : K →₀ ℕ)
      (hterm : ∀ i l j : K, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c (A i l * B l j) d m n = 0) :
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i j : K, c ((A * B) i j) d m n = 0 := by
    classical
    let Nentry : K → K → ℕ := fun i j =>
      (Finset.univ : Finset K).sup fun l => (hterm i l j).choose
    let Nall : ℕ :=
      ((Finset.univ : Finset K).product (Finset.univ : Finset K)).sup fun ij : K × K =>
        Nentry ij.1 ij.2
    refine ⟨Nall, ?_⟩
    intro n hn i j
    rw [hmat_mul_coeff A B i j d m n]
    apply Finset.sum_eq_zero
    intro l _
    have hNentry_le : Nentry i j ≤ Nall := by
      have hmem : (i, j) ∈ (Finset.univ : Finset K).product (Finset.univ : Finset K) := by
        simp
      exact Finset.le_sup (f := fun ij : K × K => Nentry ij.1 ij.2) hmem
    have hth_le : (hterm i l j).choose ≤ Nentry i j := by
      dsimp only [Nentry]
      exact Finset.le_sup (f := fun l' => (hterm i l' j).choose) (Finset.mem_univ l)
    have hchoose_le : (hterm i l j).choose ≤ Nall := le_trans hth_le hNentry_le
    exact (hterm i l j).choose_spec n (le_trans hchoose_le hn)
  let qmat : D → (K →₀ ℕ) → ℕ → Matrix K K (LaurentSeries ℂ) :=
    fun d m n => Matrix.of fun i j => c (Q i j) d m n
  let rmat : D → (K →₀ ℕ) → ℕ → Matrix K K (LaurentSeries ℂ) :=
    fun d m n => Matrix.of fun i j => c ((Q * P) i j) d m n
  have hrec_matrix (d : D) (m : K →₀ ℕ) (n : ℕ) :
      χ d • qmat d m (n + 1) =
        (qmat d m n * cupL - cupL * qmat d m n) + rmat d m n := by
    apply Matrix.ext
    intro i j
    rw [Matrix.smul_apply, Matrix.add_apply]
    have h := hlog i j d m n
    rw [hcomm_entry i j d m n] at h
    simpa [qmat, rmat, Matrix.add_apply, Matrix.sub_apply] using h
  let spos : ℕ := Classical.choose hNil + 1
  have hCup_nil : cupMat ^ spos = 0 := by
    have hs := Classical.choose_spec hNil
    dsimp only [spos]
    rw [pow_succ, hs, zero_mul]
  have hcupL_pow_zero : cupL ^ spos = 0 := by
    let f : ℂ →+* LaurentSeries ℂ := HahnSeries.C
    have hmap : cupMat.map f = cupL := by
      ext i j
      rfl
    have hpow := Matrix.map_pow cupMat f spos
    rw [hCup_nil] at hpow
    have hmap0 : (0 : Matrix K K ℂ).map f = 0 := by
      ext i j
      simp
    rw [hmap0, hmap] at hpow
    exact hpow.symm
  let Lop : Matrix K K (LaurentSeries ℂ) →ₗ[LaurentSeries ℂ]
      Matrix K K (LaurentSeries ℂ) := LinearMap.mulLeft (LaurentSeries ℂ) cupL
  let Rop : Matrix K K (LaurentSeries ℂ) →ₗ[LaurentSeries ℂ]
      Matrix K K (LaurentSeries ℂ) := LinearMap.mulRight (LaurentSeries ℂ) cupL
  let ad : Matrix K K (LaurentSeries ℂ) →ₗ[LaurentSeries ℂ]
      Matrix K K (LaurentSeries ℂ) := Rop + (-Lop)
  have hLop_pow_zero : Lop ^ spos = 0 := by
    rw [LinearMap.pow_mulLeft, hcupL_pow_zero]
    simpa using (LinearMap.mulLeft_zero_eq_zero
      (R := LaurentSeries ℂ) (A := Matrix K K (LaurentSeries ℂ)))
  have hRop_pow_zero : Rop ^ spos = 0 := by
    rw [LinearMap.pow_mulRight, hcupL_pow_zero]
    simpa using (LinearMap.mulRight_zero_eq_zero
      (R := LaurentSeries ℂ) (A := Matrix K K (LaurentSeries ℂ)))
  have hcommRL : Commute Rop Lop := by
    unfold Commute
    apply LinearMap.ext
    intro M
    change Rop (Lop M) = Lop (Rop M)
    simp only [Rop, Lop, LinearMap.mulRight_apply, LinearMap.mulLeft_apply]
    rw [Matrix.mul_assoc]
  have had_apply (M : Matrix K K (LaurentSeries ℂ)) :
      ad M = M * cupL - cupL * M := by
    simp only [ad, Rop, Lop, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.mulRight_apply, LinearMap.mulLeft_apply, sub_eq_add_neg]
  have hLop_pow_succ_apply (j : ℕ) (M : Matrix K K (LaurentSeries ℂ)) :
      (Lop ^ (j + 1)) M = Lop ((Lop ^ j) M) := by
    rw [pow_succ']
    rfl
  have hNop_apply (j : ℕ) (M : Matrix K K (LaurentSeries ℂ)) :
      ((-Lop) ^ j) M = (Lop ^ j) M ∨ ((-Lop) ^ j) M = -((Lop ^ j) M) := by
    induction j generalizing M with
    | zero =>
      left
      simp
    | succ j ih =>
      rcases ih M with h | h
      · right
        rw [pow_succ']
        change (-Lop) (((-Lop) ^ j) M) = -((Lop ^ (j + 1)) M)
        rw [h, LinearMap.neg_apply, ← hLop_pow_succ_apply j M]
      · left
        rw [pow_succ']
        change (-Lop) (((-Lop) ^ j) M) = (Lop ^ (j + 1)) M
        rw [h, LinearMap.neg_apply, map_neg, neg_neg]
        exact (hLop_pow_succ_apply j M).symm
  have had_pow_zero : ad ^ (2 * spos) = 0 := by
    dsimp only [ad]
    have hcomm : Commute Rop (-Lop) := by
      change Rop * (-Lop) = (-Lop) * Rop
      apply LinearMap.ext
      intro M
      change Rop ((-Lop) M) = (-Lop) (Rop M)
      have hRL : Rop (Lop M) = Lop (Rop M) := by
        have h := congrArg (fun f : Matrix K K (LaurentSeries ℂ) →ₗ[LaurentSeries ℂ]
            Matrix K K (LaurentSeries ℂ) => f M) hcommRL.eq
        simpa using h
      rw [LinearMap.neg_apply, LinearMap.neg_apply, map_neg, hRL]
    rw [hcomm.add_pow (2 * spos)]
    apply Finset.sum_eq_zero
    intro m hm
    have hmle : m ≤ 2 * spos := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    by_cases hms : spos ≤ m
    · have hRzero : Rop ^ m = 0 := by
        have hm_eq : m = spos + (m - spos) := by omega
        rw [hm_eq, pow_add, hRop_pow_zero, zero_mul]
      rw [hRzero, zero_mul, zero_mul]
    · have hms_lt : m < spos := lt_of_not_ge hms
      have h2s : spos ≤ 2 * spos - m := by omega
      have hLzero : (-Lop) ^ (2 * spos - m) = 0 := by
        have hbase : Lop ^ (2 * spos - m) = 0 := by
          have heq : 2 * spos - m = spos + (2 * spos - m - spos) := by omega
          rw [heq, pow_add, hLop_pow_zero, zero_mul]
        apply LinearMap.ext
        intro M
        show ((-Lop) ^ (2 * spos - m)) M = 0
        have hbase_M : (Lop ^ (2 * spos - m)) M = 0 := by
          rw [hbase]
          rfl
        rcases hNop_apply (2 * spos - m) M with h | h
        · rw [h, hbase_M]
        · rw [h, hbase_M, neg_zero]
      rw [hLzero, mul_zero, zero_mul]
  have had_smul_ℂ (a : ℂ) (M : Matrix K K (LaurentSeries ℂ)) :
      ad (a • M) = a • ad M := by
    have hsmulL : ∀ N : Matrix K K (LaurentSeries ℂ),
        a • N = (HahnSeries.C (Γ := ℤ) (R := ℂ) a) • N := by
      intro N
      apply Matrix.ext
      intro i j
      rw [Matrix.smul_apply, Matrix.smul_apply,
        ← HahnSeries.C_mul_eq_smul (Γ := ℤ) (R := ℂ) (r := a) (x := N i j),
        Algebra.smul_def (HahnSeries.C (Γ := ℤ) (R := ℂ) a) (N i j),
        Algebra.algebraMap_self_apply]
    rw [hsmulL M, map_smul, ← hsmulL (ad M)]
  have had_pow_succ_apply (k : ℕ) (M : Matrix K K (LaurentSeries ℂ)) :
      (ad ^ (k + 1)) M = ad ((ad ^ k) M) := by
    rw [pow_succ']
    rfl
  have hiter_zero (d : D) (m : K →₀ ℕ) (N : ℕ)
      (hrmat0 : ∀ n : ℕ, N ≤ n → rmat d m n = 0) (hd : d ≠ 0) :
      ∃ Nf : ℕ, ∀ n : ℕ, Nf ≤ n → qmat d m n = 0 := by
    let lam : ℂ := (χ d)⁻¹
    have hχd : χ d ≠ 0 := hχ d hd
    have hstep (n : ℕ) (hn : N ≤ n) :
        qmat d m (n + 1) = lam • ad (qmat d m n) := by
      have hmul : χ d • qmat d m (n + 1) = ad (qmat d m n) := by
        rw [hrec_matrix d m n, had_apply]
        rw [hrmat0 n hn, add_zero]
      calc qmat d m (n + 1)
          = (1 : ℂ) • qmat d m (n + 1) := (one_smul ℂ _).symm
        _ = (lam * χ d) • qmat d m (n + 1) := by
              congr 1
              dsimp only [lam]
              exact (inv_mul_cancel₀ hχd).symm
        _ = lam • (χ d • qmat d m (n + 1)) := by rw [smul_smul]
        _ = lam • ad (qmat d m n) := by rw [hmul]
    let M := 2 * spos
    have hiter : ∀ k : ℕ, qmat d m (N + k) =
        (lam ^ k) • ((ad ^ k) (qmat d m N)) := by
      intro k
      induction k with
      | zero =>
        simp only [pow_zero, Nat.add_zero]
        rw [one_smul]
        simp
      | succ k ih =>
        have hsk := hstep (N + k) (Nat.le_add_right N k)
        have hpow := had_pow_succ_apply k (qmat d m N)
        calc qmat d m (N + (k + 1))
            = qmat d m ((N + k) + 1) := by rw [Nat.add_assoc]
          _ = lam • ad (qmat d m (N + k)) := hsk
          _ = lam • ad ((lam ^ k) • ((ad ^ k) (qmat d m N))) := by rw [ih]
          _ = lam • ((lam ^ k) • ad ((ad ^ k) (qmat d m N))) := by rw [had_smul_ℂ]
          _ = (lam * lam ^ k) • ad ((ad ^ k) (qmat d m N)) := by rw [smul_smul]
          _ = (lam ^ (k + 1)) • (ad ^ (k + 1)) (qmat d m N) := by
                rw [hpow, pow_succ']
    have hMzero : (ad ^ M) (qmat d m N) = 0 := by
      have h0 := congrArg (fun f : Matrix K K (LaurentSeries ℂ) →ₗ[LaurentSeries ℂ]
          Matrix K K (LaurentSeries ℂ) => f (qmat d m N)) had_pow_zero
      simpa [M] using h0
    have hNM : qmat d m (N + M) = 0 := by
      have h := hiter M
      rw [hMzero] at h
      rw [hMat_smul_zero (lam ^ M) (0 : Matrix K K (LaurentSeries ℂ)) rfl] at h
      exact h
    have hstep_zero (k : ℕ) (hk : N ≤ k) (hq : qmat d m k = 0) :
        qmat d m (k + 1) = 0 := by
      rw [hstep k hk, hq, map_zero]
      exact hMat_smul_zero lam (0 : Matrix K K (LaurentSeries ℂ)) rfl
    refine ⟨N + M, ?_⟩
    intro n hn
    have hfin : ∀ t : ℕ, qmat d m (N + M + t) = 0 := by
      intro t
      induction t with
      | zero => simpa using hNM
      | succ t ih =>
        have hk : N ≤ N + M + t := by omega
        have hz := hstep_zero (N + M + t) hk ih
        simpa [Nat.add_assoc] using hz
    have hn_eq : n = N + M + (n - (N + M)) := by omega
    rw [hn_eq]
    exact hfin (n - (N + M))
  let Van : D → (K →₀ ℕ) → Prop := fun d m =>
    ∃ n0 : ℕ, ∀ i j n, n0 ≤ n → c (Q i j) d m n = 0
  let Eset : D → Finset D := fun d => (hfin (e d)).toFinset
  have hE_mem (d x : D) : x ∈ Eset d ↔ e x ≤ e d := by
    dsimp only [Eset]
    rw [Set.Finite.mem_toFinset]
    rfl
  have hVanEnergy : ∀ (r : ℕ) (d : D), (Eset d).card = r → ∀ m, Van d m := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro d hcard m
      by_cases hd : d = 0
      · subst hd
        have hInner : ∀ (t : ℕ) (m : K →₀ ℕ), Finsupp.degree m = t → Van 0 m := by
          intro t
          induction t using Nat.strong_induction_on with
          | ind t iht =>
            intro m hmdeg
            by_cases hm0 : m = 0
            · subst hm0
              refine ⟨1, fun i j n hn => ?_⟩
              rw [h0 i j n, hcoeff_one i j 0 0 n]
              have hn0 : n ≠ 0 := by omega
              simp [hn0]
            · by_cases hsq : TauCeti.OddSquarefree p m
              · have hsupp : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
                obtain ⟨l, hl⟩ := hsupp
                have hlne : m l ≠ 0 := Finsupp.mem_support_iff.mp hl
                let m' : K →₀ ℕ := m.erase l + Finsupp.single l (m l - 1)
                have hml_pos : 1 ≤ m l := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hlne)
                have hm'add : m' + Finsupp.single l 1 = m := by
                  dsimp only [m']
                  rw [add_assoc, ← Finsupp.single_add, Nat.sub_add_cancel hml_pos]
                  rw [add_comm]
                  exact Finsupp.single_add_erase l m
                have hmdeg' : Finsupp.degree m' < t := by
                  have hdeg_eq : Finsupp.degree m = Finsupp.degree m' + 1 := by
                    rw [← hm'add]
                    simp [map_add, Finsupp.degree_single]
                  omega
                have hq0 : ∀ i j : K, c (Q i j) 0 m 0 = 0 := by
                  intro i j
                  have hd0 := (hbulk l i j m' 0).1
                  rw [hpd_coeff l (Q i j) 0 m' 0] at hd0
                  rw [hm'add] at hd0
                  exact hscalar_zero hd0
                have hRHS_mat_van : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i j : K,
                    c ((Q * pot.map (pd l)) i j) 0 m' n = 0 := by
                  refine hmat_prod_van Q (pot.map (pd l)) 0 m' ?_
                  intro i l' j
                  exact hproduct_loop_zero (Q i l') (pd l (pot l' j)) m' t hmdeg'
                    (fun m1 hdeg1 =>
                      let hv := iht (Finsupp.degree m1) hdeg1 m1 rfl
                      ⟨hv.choose, fun n hn => hv.choose_spec i l' n hn⟩)
                    (fun d2 m2 n2 hn2 => hpot_pd_pow l l' j d2 m2 n2 hn2)
                obtain ⟨NR, hNR⟩ := hRHS_mat_van
                refine ⟨NR + 1, fun i j k hk => ?_⟩
                rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨n, rfl⟩
                have hn : NR ≤ n := by omega
                have hdstep := (hbulk l i j m' n).2
                rw [hpd_coeff l (Q i j) 0 m' (n + 1)] at hdstep
                rw [hm'add, hNR n hn i j] at hdstep
                exact hscalar_zero hdstep
              · refine ⟨0, fun i j n _ => ?_⟩
                dsimp only [c]
                rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq]
                simp
        exact hInner (Finsupp.degree m) m rfl
      · have hterm : ∀ i l j : K, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → c (Q i l * P l j) d m n = 0 := by
          intro i l j
          refine hproduct_van (Q i l) (P l j) d m (hP_loop0 l j) (hP_pow l j) ?_
          intro d1 hlt m1
          have hsub : Eset d1 ⊆ Eset d := fun x hx =>
            (hE_mem d x).mpr (le_trans ((hE_mem d1 x).mp hx) hlt.le)
          have hdmem : d ∈ Eset d := (hE_mem d d).mpr le_rfl
          have hdnot : d ∉ Eset d1 := by
            intro hmem
            have hle : e d ≤ e d1 := (hE_mem d1 d).mp hmem
            linarith
          have hssub : Eset d1 ⊂ Eset d := by
            rw [Finset.ssubset_iff_subset_ne]
            exact ⟨hsub, fun heq => hdnot (by rw [heq]; exact hdmem)⟩
          have hcardlt : (Eset d1).card < r := by
            have hcardlt0 := Finset.card_lt_card hssub
            omega
          have hVan_d1 : Van d1 m1 := ih (Eset d1).card hcardlt d1 rfl m1
          obtain ⟨N, hN⟩ := hVan_d1
          exact ⟨N, fun n hn => hN i l n hn⟩
        obtain ⟨NP, hNP⟩ := hmat_prod_van Q P d m hterm
        have hrmat0 : ∀ n : ℕ, NP ≤ n → rmat d m n = 0 := by
          intro n hn
          apply Matrix.ext
          intro i j
          dsimp only [rmat, Matrix.of_apply, Matrix.zero_apply]
          exact hNP n hn i j
        obtain ⟨Nf, hNf⟩ := hiter_zero d m NP hrmat0 hd
        refine ⟨Nf, fun i j n hn => ?_⟩
        have hmat : qmat d m n = 0 := hNf n hn
        have h := congrFun (congrFun hmat i) j
        simpa [qmat] using h
  have hVanAll : ∀ d m, Van d m := fun d m => hVanEnergy (Eset d).card d rfl m
  refine ⟨fun d m => hVanAll d m, ?_⟩
  intro i j d m
  by_cases hdm0 : d = 0 ∧ m = 0
  · rcases hdm0 with ⟨rfl, rfl⟩
    exact h0 i j 0
  · have hQzero : c (Q i j) d m 0 = 0 := by
      by_cases hd : d = 0
      · subst hd
        have hmne : m ≠ 0 := fun hm => hdm0 ⟨rfl, hm⟩
        have hsupp : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hmne
        obtain ⟨l, hl⟩ := hsupp
        have hlne : m l ≠ 0 := Finsupp.mem_support_iff.mp hl
        let m' : K →₀ ℕ := m.erase l + Finsupp.single l (m l - 1)
        have hml_pos : 1 ≤ m l := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hlne)
        have hm'add : m' + Finsupp.single l 1 = m := by
          dsimp only [m']
          rw [add_assoc, ← Finsupp.single_add, Nat.sub_add_cancel hml_pos]
          rw [add_comm]
          exact Finsupp.single_add_erase l m
        have hd0 := (hbulk l i j m' 0).1
        rw [hpd_coeff l (Q i j) 0 m' 0] at hd0
        rw [hm'add] at hd0
        exact hscalar_zero hd0
      · exact hsmul_eq_zero_of_ne (hχ d hd) (hlog0 i j d m)
    rw [hQzero, hcoeff_one i j d m 0]
    have hfalse : ¬ (i = j ∧ d = 0 ∧ m = 0 ∧ (0 : ℕ) = 0) := by
      intro h
      exact hdm0 ⟨h.2.1, h.2.2.1⟩
    rw [if_neg hfalse]

end HodgeAtoms

