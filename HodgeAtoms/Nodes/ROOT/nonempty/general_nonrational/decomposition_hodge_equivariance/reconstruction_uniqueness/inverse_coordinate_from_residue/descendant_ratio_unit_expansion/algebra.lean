module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport

public noncomputable section

open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Coefficients of a matrix over the power-series Novikov ring applied to a vector of complex
constants, read at all three indices and the loop degree. -/
theorem constVector_mulVec_coeff
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ) (c : K → ℂ)
    (M : Matrix K K (𝒮(p, e, PowerSeries (LaurentSeries ℂ))))
    (i : K) (d : D) (m : K →₀ ℕ) (k : ℤ) (n : ℕ) :
    let unitVec : K → 𝒮(p, e, PowerSeries (LaurentSeries ℂ)) := fun j =>
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p
          (AlgHom.id (PowerSeries (LaurentSeries ℂ)) (PowerSeries (LaurentSeries ℂ)))
          (PowerSeries.C (HahnSeries.single (0 : ℤ) (c j))))
    (PowerSeries.coeff n ((((M.mulVec unitVec) i).coeff d).coeff m)).coeff k =
      ∑ j : K,
        (PowerSeries.coeff n (((M i j).coeff d).coeff m)).coeff k * c j := by
  classical
  intro unitVec
  let A := PowerSeries (LaurentSeries ℂ)
  let origin : 𝒮(p, e, A) → 𝒮(p, e, A) := fun a =>
    TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A A) ((a.coeff 0).coeff 0))
  let Vmat : Matrix K K (𝒮(p, e, A)) := fun l _ => unitVec l
  have hVmat_origin : Vmat.map origin = Vmat := by
    refine Matrix.ext fun l j => ?_
    simp only [Vmat]
    change origin (unitVec l) = unitVec l
    simp only [origin, unitVec]
    rw [TauCeti.NovikovSeries.coeff_single_same,
      TauCeti.SuperMvPowerSeries.coeff_zero_C]
  have hmv : (M * Vmat) i i = (M.mulVec unitVec) i := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, Vmat]
  have hcoeff := (const_matrix_mul_coeff p e Vmat M hVmat_origin i i d m).2
  rw [hmv] at hcoeff
  rw [hcoeff]
  have hVentry (l : K) : ((Vmat l i).coeff 0).coeff 0 =
      (PowerSeries.C (HahnSeries.single (0 : ℤ) (c l)) : A) := by
    simp only [Vmat, unitVec]
    rw [TauCeti.NovikovSeries.coeff_single_same,
      TauCeti.SuperMvPowerSeries.coeff_zero_C]
  rw [map_sum]
  rw [HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hVentry l, PowerSeries.coeff_mul_C, HahnSeries.coeff_mul_single_zero]

/-- The algebra of the unit column of the normalized power-series fundamental solution:
over the origin-normalized matrix, if the zero and first loop coefficients of the unit column
are prescribed, then the same holds for the quotient by the origin. -/
theorem unit_expansion_of_origin
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K] [DecidableEq K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d : D, d ≠ 0 → 0 < e d)
    (desc : Matrix K K (𝒮(p, e, PowerSeries (LaurentSeries ℂ))))
    (c : K → ℂ)
    (u : K → 𝒮(p, e, LaurentSeries ℂ)) :
    let A := PowerSeries (LaurentSeries ℂ)
    let R := 𝒮(p, e, A)
    let coefPow (a : R) (d : D) (m : K →₀ ℕ) (k : ℤ) (n : ℕ) : ℂ :=
      (PowerSeries.coeff n ((a.coeff d).coeff m)).coeff k
    let unitVec : K → R := fun j =>
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A A)
          (PowerSeries.C (HahnSeries.single (0 : ℤ) (c j))))
    let origin (a : R) : R :=
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A A) ((a.coeff 0).coeff 0))
    let B : Matrix K K R := desc.map origin
    let U : Matrix K K R := Ring.inverse B * desc
    (∀ i j, PowerSeries.coeff 0 (((desc i j).coeff 0).coeff 0) =
      if i = j then 1 else 0) →
    (∀ i k, coefPow ((B.mulVec unitVec) i) 0 0 k 1 = 0) →
    (∀ i d m k, coefPow ((desc.mulVec unitVec) i) d m k 0 =
      if d = 0 ∧ m = 0 ∧ k = 0 then c i else 0) →
    (∀ i d m k, coefPow ((desc.mulVec unitVec) i) d m k 1 =
      ((-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val)) *
        (((u i).coeff d).coeff m).coeff k) →
    IsUnit B ∧
    (∀ i d m k, coefPow ((U.mulVec unitVec) i) d m k 0 =
      if d = 0 ∧ m = 0 ∧ k = 0 then c i else 0) ∧
    (∀ i d m k, coefPow ((U.mulVec unitVec) i) d m k 1 =
      ((-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val)) *
        (((u i).coeff d).coeff m).coeff k) := by
  classical
  intro A R coefPow unitVec origin B U hB0 hBu hW0 hW1
  let sgn (m : K →₀ ℕ) (i : K) : ℂ :=
    (-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val)
  let twist (i : K) (d : D) (m : K →₀ ℕ) : LaurentSeries ℂ :=
    (HahnSeries.single (0 : ℤ) (sgn m i) : LaurentSeries ℂ) *
      ((u i).coeff d).coeff m
  let t (i : K) : R :=
    { coeff := fun d =>
        { coeff := fun m =>
            (if d = 0 ∧ m = 0 then
              (PowerSeries.C (HahnSeries.single (0 : ℤ) (c i)) : A) else 0) +
              PowerSeries.monomial 1 (twist i d m)
          coeff_eq_zero_of_not_oddSquarefree := by
            intro m hm
            have hm0 : m ≠ 0 := by
              intro h
              subst h
              exact hm (TauCeti.oddSquarefree_zero p)
            have hu0 : ((u i).coeff d).coeff m = 0 :=
              TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm
            simp only [hm0, and_false, if_false, zero_add, twist, hu0, mul_zero,
              map_zero] }
      finite_lt := fun C => by
        refine (Set.Finite.insert (0 : D) ((u i).finite_lt C)).subset ?_
        intro d hd
        by_cases hd0 : d = 0
        · exact Or.inl hd0
        · refine Or.inr ⟨?_, hd.2⟩
          intro hu0
          apply hd.1
          refine TauCeti.SuperMvPowerSeries.ext (funext fun m => ?_)
          have hcoeff : ((u i).coeff d).coeff m = 0 := by
            simp [hu0]
          have hd0' : ¬ (d = 0 ∧ m = 0) := fun h => hd0 h.1
          simp only [hd0', if_false, zero_add, twist, hcoeff, mul_zero, map_zero]
          exact (TauCeti.SuperMvPowerSeries.coeff_zero m).symm }
  have hhom := origin_ringHom_matrix (A := A) p e hp
  let BA : Matrix K K A := fun i j => ((desc i j).coeff 0).coeff 0
  have hB_apply : ∀ i j, B i j = TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A A) (BA i j)) := by
    intro i j
    rfl
  have hBfix : B.map origin = B := by
    refine Matrix.ext fun i j => ?_
    simp only [B, Matrix.map_apply]
    simpa only [origin] using hhom.1 (desc i j)
  have hB_unit : IsUnit B := by
    let constHom : A →+* R :=
      { toFun := fun a => TauCeti.NovikovSeries.single 0
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A A) a)
        map_zero' := by rw [map_zero, TauCeti.NovikovSeries.single_zero]
        map_one' := by rw [map_one, TauCeti.NovikovSeries.single_zero_one]
        map_add' := fun a b => by rw [map_add, TauCeti.NovikovSeries.single_add]
        map_mul' := fun a b => by
          rw [map_mul, TauCeti.NovikovSeries.single_mul_single, zero_add] }
    have hBeq : B = (RingHom.mapMatrix constHom) BA := by
      refine Matrix.ext fun i j => ?_
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, hB_apply]
      rfl
    have hBA0 : ∀ i j, PowerSeries.constantCoeff (BA i j) =
        (if i = j then 1 else 0 : LaurentSeries ℂ) := by
      intro i j
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hB0 i j
    have hdet0 : PowerSeries.constantCoeff (Matrix.det BA) = 1 := by
      rw [RingHom.map_det]
      have hmat : (RingHom.mapMatrix PowerSeries.constantCoeff) BA =
          (1 : Matrix K K (LaurentSeries ℂ)) := by
        refine Matrix.ext fun i j => ?_
        rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
        exact hBA0 i j
      rw [hmat]
      simp
    have hdet_unit : IsUnit (Matrix.det BA) :=
      PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hdet0]; exact isUnit_one)
    have hBA_unit : IsUnit BA := (Matrix.isUnit_iff_isUnit_det BA).mpr hdet_unit
    rw [hBeq]
    exact hBA_unit.map (RingHom.mapMatrix constHom)
  have hCfix : (Ring.inverse B).map origin = Ring.inverse B := by
    have hEqH : (fun a b => @LinearOrder.toDecidableEq K ‹LinearOrder K› a b) =
        inferInstanceAs (DecidableEq K) := Subsingleton.elim _ _
    have hEqS := congrArg (fun H =>
      @Matrix.semiring K R TauCeti.NovikovSeries.instSemiring ‹Fintype K› H) hEqH.symm
    have hEqM := congrArg (@Semiring.toMonoid (Matrix K K R)) hEqS.symm
    have hB_unit_LO := hEqM ▸ hB_unit
    have hinv := (hhom.2.2.2 B hB_unit_LO).2
    have hBfix' : B.map (fun a => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id A A) ((a.coeff 0).coeff 0))) = B := hBfix
    rw [hBfix'] at hinv
    have hEqM2 := congrArg (@Semiring.toMonoidWithZero (Matrix K K R)) hEqS.symm
    exact hEqM2 ▸ hinv
  have hadd_coeff : ∀ (a b : R) (d : D) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (a + b) d m k n = coefPow a d m k n + coefPow b d m k n := by
    intro a b d m k n
    dsimp only [coefPow]
    rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
      map_add, HahnSeries.coeff_add]
  have hsub_coeff : ∀ (a b : R) (d : D) (m : K →₀ ℕ) (k : ℤ) (n : ℕ),
      coefPow (a - b) d m k n = coefPow a d m k n - coefPow b d m k n := by
    intro a b d m k n
    dsimp only [coefPow]
    rw [sub_eq_add_neg, TauCeti.NovikovSeries.coeff_add,
      TauCeti.NovikovSeries.coeff_neg, TauCeti.SuperMvPowerSeries.coeff_add,
      TauCeti.SuperMvPowerSeries.coeff_neg, map_add, map_neg,
      HahnSeries.coeff_add, HahnSeries.coeff_neg]
    ring
  have htA (i : K) (d : D) (m : K →₀ ℕ) :
      ((t i).coeff d).coeff m =
        (if d = 0 ∧ m = 0 then
          (PowerSeries.C (HahnSeries.single (0 : ℤ) (c i)) : A) else 0) +
          PowerSeries.monomial 1 (twist i d m) := by
    simp only [t]
  have htCoeff0A (l : K) (d : D) (m : K →₀ ℕ) :
      PowerSeries.coeff 0 (((t l).coeff d).coeff m) =
        (if d = 0 ∧ m = 0 then
          (HahnSeries.single (0 : ℤ) (c l) : LaurentSeries ℂ) else 0) := by
    rw [htA, map_add, PowerSeries.coeff_monomial]
    have h01 : (0 : ℕ) ≠ 1 := by decide
    rw [if_neg h01, add_zero]
    by_cases hdm : d = 0 ∧ m = 0
    · rw [if_pos hdm, if_pos hdm, PowerSeries.coeff_zero_C]
    · rw [if_neg hdm, if_neg hdm]
      simp
  have ht0 : ∀ i d m k, coefPow (t i) d m k 0 =
      if d = 0 ∧ m = 0 ∧ k = 0 then c i else 0 := by
    intro i d m k
    dsimp only [coefPow]
    rw [htCoeff0A i d m]
    by_cases hdm : d = 0 ∧ m = 0
    · rw [if_pos hdm]
      by_cases hk : k = 0
      · subst hk
        rw [HahnSeries.coeff_single_same]
        simp [hdm]
      · have hnot : ¬ (d = 0 ∧ m = 0 ∧ k = 0) := fun h => hk h.2.2
        rw [HahnSeries.coeff_single_of_ne hk, if_neg hnot]
    · have hnot : ¬ (d = 0 ∧ m = 0 ∧ k = 0) := fun h => hdm ⟨h.1, h.2.1⟩
      rw [if_neg hdm, if_neg hnot]
      simp
  have ht1 : ∀ i d m k, coefPow (t i) d m k 1 =
      sgn m i * (((u i).coeff d).coeff m).coeff k := by
    intro i d m k
    dsimp only [coefPow]
    rw [htA, map_add]
    have hsecond : PowerSeries.coeff 1 (PowerSeries.monomial 1 (twist i d m)) =
        twist i d m := by simp
    rw [hsecond]
    have hfirst : PowerSeries.coeff 1
        (if d = 0 ∧ m = 0 then
          (PowerSeries.C (HahnSeries.single (0 : ℤ) (c i)) : A) else 0) = 0 := by
      by_cases hdm : d = 0 ∧ m = 0
      · rw [if_pos hdm, PowerSeries.coeff_C]
        simp
      · rw [if_neg hdm]
        rfl
    rw [hfirst, zero_add]
    simp only [twist, HahnSeries.coeff_single_zero_mul]
  have htwist_coeff : ∀ (l : K) (d : D) (m : K →₀ ℕ) (k : ℤ),
      (twist l d m).coeff k =
        sgn m l * (((u l).coeff d).coeff m).coeff k := by
    intro l d m k
    simp only [twist, HahnSeries.coeff_single_zero_mul]
  have hprod0 (a b : A) :
      PowerSeries.coeff 0 (a * b) =
        PowerSeries.coeff 0 a * PowerSeries.coeff 0 b := by
    rw [PowerSeries.coeff_mul]
    simp
  have hprod1 (a b : A) :
      PowerSeries.coeff 1 (a * b) =
        PowerSeries.coeff 0 a * PowerSeries.coeff 1 b +
          PowerSeries.coeff 1 a * PowerSeries.coeff 0 b := by
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_eq_image]
    rw [Finset.sum_image]
    · simp [Finset.sum_range_succ]
    · intro x _ y _ hxy
      exact congrArg Prod.fst hxy
  have hBentries (i l : K) : ((B i l).coeff 0).coeff 0 = BA i l := by
    rw [hB_apply]
    rw [TauCeti.NovikovSeries.coeff_single_same,
      TauCeti.SuperMvPowerSeries.coeff_zero_C]
  have hUnitEntry (l : K) : ((unitVec l).coeff 0).coeff 0 =
      (PowerSeries.C (HahnSeries.single (0 : ℤ) (c l)) : A) := by
    simp only [unitVec]
    rw [TauCeti.NovikovSeries.coeff_single_same,
      TauCeti.SuperMvPowerSeries.coeff_zero_C]
  have hBmul_coeff : ∀ (v : K → R) (i : K) (d : D) (m : K →₀ ℕ),
      (((B.mulVec v) i).coeff d).coeff m =
        ∑ l : K, ((B i l).coeff 0).coeff 0 * ((v l).coeff d).coeff m := by
    intro v i d m
    let Vmat : Matrix K K R := fun l _ => v l
    have hmv : (B * Vmat) i i = (B.mulVec v) i := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct, Vmat]
    have h := (const_matrix_mul_coeff p e B Vmat hBfix i i d m).1
    rw [hmv] at h
    exact h
  have hBmul_t0 : ∀ i d m k, coefPow ((B.mulVec t) i) d m k 0 =
      if d = 0 ∧ m = 0 ∧ k = 0 then c i else 0 := by
    intro i d m k
    dsimp only [coefPow]
    rw [hBmul_coeff t i d m]
    rw [map_sum]
    rw [HahnSeries.coeff_sum]
    have hterm : ∀ l : K,
        (PowerSeries.coeff 0 (((B i l).coeff 0).coeff 0 *
            ((t l).coeff d).coeff m)).coeff k =
          (if i = l then (1 : ℂ) else 0) *
            (if d = 0 ∧ m = 0 ∧ k = 0 then c l else 0) := by
      intro l
      rw [hprod0, hBentries i l, hB0 i l, htCoeff0A l d m]
      by_cases hil : i = l
      · subst hil
        simp only [if_true, one_mul]
        by_cases hdm : d = 0 ∧ m = 0
        · rw [if_pos hdm]
          by_cases hk : k = 0
          · subst hk
            rw [HahnSeries.coeff_single_same]
            simp [hdm]
          · have hnot : ¬ (d = 0 ∧ m = 0 ∧ k = 0) := fun h => hk h.2.2
            rw [HahnSeries.coeff_single_of_ne hk, if_neg hnot]
        · have hnot : ¬ (d = 0 ∧ m = 0 ∧ k = 0) := fun h => hdm ⟨h.1, h.2.1⟩
          rw [if_neg hdm, if_neg hnot]
          simp
      · rw [if_neg hil, if_neg hil]
        simp
    simp_rw [hterm]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli
      have hil : i ≠ l := fun h => hli h.symm
      simp [hil]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hBmul_t1 : ∀ i d m k, coefPow ((B.mulVec t) i) d m k 1 =
      ((-1 : ℂ) ^ (TauCeti.oddDegree p m * (p i).val)) *
        (((u i).coeff d).coeff m).coeff k := by
    intro i d m k
    dsimp only [coefPow]
    rw [hBmul_coeff t i d m]
    rw [map_sum]
    rw [HahnSeries.coeff_sum]
    have hsecond :
        (∑ l : K,
          (PowerSeries.coeff 1 (BA i l)).coeff k *
            (if d = 0 ∧ m = 0 then c l else 0)) = 0 := by
      by_cases hdm : d = 0 ∧ m = 0
      · simp only [hdm, and_self, if_true]
        have hBu' : (PowerSeries.coeff 1
            (∑ l : K, ((B i l).coeff 0).coeff 0 *
              ((unitVec l).coeff 0).coeff 0)).coeff k = 0 := by
          have hunit_coeff := hBmul_coeff unitVec i 0 0
          rw [← hunit_coeff]
          exact hBu i k
        rw [map_sum] at hBu'
        rw [HahnSeries.coeff_sum] at hBu'
        simp only [hBentries, hUnitEntry] at hBu'
        rw [← hBu']
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [hprod1]
        have hC1 : PowerSeries.coeff 1
            (PowerSeries.C (HahnSeries.single (0 : ℤ) (c l)) : A) = 0 := by
          simp only [PowerSeries.coeff_C, one_ne_zero, if_false]
        simp only [hC1, PowerSeries.coeff_zero_C, mul_zero, zero_mul, zero_add]
        rw [HahnSeries.coeff_mul_single_zero]
      · have hdm' : ¬ (d = 0 ∧ m = 0) := hdm
        simp only [hdm', if_false, mul_zero, Finset.sum_const_zero]
    have hterm : ∀ l : K,
        (PowerSeries.coeff 1 (((B i l).coeff 0).coeff 0 *
            ((t l).coeff d).coeff m)).coeff k =
          (if i = l then
            sgn m l * (((u l).coeff d).coeff m).coeff k else 0) +
            (PowerSeries.coeff 1 (BA i l)).coeff k *
              (if d = 0 ∧ m = 0 then c l else 0) := by
      intro l
      rw [hprod1, hBentries i l, hB0 i l]
      have ht1A : PowerSeries.coeff 1 (((t l).coeff d).coeff m) = twist l d m := by
        rw [htA, map_add]
        have hsecond : PowerSeries.coeff 1 (PowerSeries.monomial 1 (twist l d m)) =
            twist l d m := by simp
        rw [hsecond]
        have hzero : PowerSeries.coeff 1
            (if d = 0 ∧ m = 0 then
              (PowerSeries.C (HahnSeries.single (0 : ℤ) (c l)) : A) else 0) = 0 := by
          by_cases hdm : d = 0 ∧ m = 0
          · rw [if_pos hdm, PowerSeries.coeff_C]
            simp
          · rw [if_neg hdm]
            rfl
        rw [hzero, zero_add]
      rw [ht1A, htCoeff0A l d m, HahnSeries.coeff_add]
      by_cases hil : i = l
      · subst hil
        simp only [if_true, one_mul]
        by_cases hdm : d = 0 ∧ m = 0
        · rw [if_pos hdm, if_pos hdm, htwist_coeff i d m k,
            HahnSeries.coeff_mul_single_zero]
        · have hdm' : ¬ (d = 0 ∧ m = 0) := hdm
          rw [if_neg hdm, if_neg hdm]
          simp only [mul_zero, HahnSeries.coeff_zero, add_zero]
          rw [htwist_coeff i d m k]
      · rw [if_neg hil, if_neg hil, zero_mul, zero_add, HahnSeries.coeff_zero]
        by_cases hdm : d = 0 ∧ m = 0
        · rw [if_pos hdm, if_pos hdm, zero_add, HahnSeries.coeff_mul_single_zero]
        · rw [if_neg hdm, if_neg hdm]
          simp only [mul_zero, HahnSeries.coeff_zero]
          simp
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    have hfirst : (∑ l : K, (if i = l then
        sgn m l * (((u l).coeff d).coeff m).coeff k else 0)) =
        sgn m i * (((u i).coeff d).coeff m).coeff k := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro l _ hli
        have hil : i ≠ l := fun h => hli h.symm
        simp [hil]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hfirst, hsecond, add_zero]
  let w : K → R := desc.mulVec unitVec
  let r : K → R := fun i => w i - (B.mulVec t) i
  have hr0 : ∀ i d m k, coefPow (r i) d m k 0 = 0 := by
    intro i d m k
    simp only [r, w]
    rw [hsub_coeff, hW0, hBmul_t0]
    ring
  have hr1 : ∀ i d m k, coefPow (r i) d m k 1 = 0 := by
    intro i d m k
    simp only [r, w]
    rw [hsub_coeff, hW1, hBmul_t1]
    ring
  have hrA0 : ∀ (l : K) (d : D) (m : K →₀ ℕ),
      PowerSeries.coeff 0 (((r l).coeff d).coeff m) = 0 := by
    intro l d m
    apply HahnSeries.ext
    funext k
    exact hr0 l d m k
  have hrA1 : ∀ (l : K) (d : D) (m : K →₀ ℕ),
      PowerSeries.coeff 1 (((r l).coeff d).coeff m) = 0 := by
    intro l d m
    apply HahnSeries.ext
    funext k
    exact hr1 l d m k
  have hCmul_coeff : ∀ (v : K → R) (i : K) (d : D) (m : K →₀ ℕ),
      ((((Ring.inverse B).mulVec v) i).coeff d).coeff m =
        ∑ l : K, (((Ring.inverse B) i l).coeff 0).coeff 0 *
          ((v l).coeff d).coeff m := by
    intro v i d m
    let Vmat : Matrix K K R := fun l _ => v l
    have hmv : (Ring.inverse B * Vmat) i i =
        ((Ring.inverse B).mulVec v) i := by
      rw [Matrix.mul_apply]
      simp only [Matrix.mulVec, dotProduct, Vmat]
    have h := (const_matrix_mul_coeff p e (Ring.inverse B) Vmat hCfix i i d m).1
    rw [hmv] at h
    exact h
  have hCr0 : ∀ i d m k,
      coefPow (((Ring.inverse B).mulVec r) i) d m k 0 = 0 := by
    intro i d m k
    dsimp only [coefPow]
    rw [hCmul_coeff r i d m, map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hprod0, hrA0 l d m]
    simp
  have hCr1 : ∀ i d m k,
      coefPow (((Ring.inverse B).mulVec r) i) d m k 1 = 0 := by
    intro i d m k
    dsimp only [coefPow]
    rw [hCmul_coeff r i d m, map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hprod1, hrA0 l d m, hrA1 l d m]
    simp
  have hw_eq : w = B.mulVec t + r := by
    funext j
    simp only [r, w, Pi.add_apply]
    abel
  have hCb : (Ring.inverse B).mulVec (B.mulVec t) = t := by
    rw [Matrix.mulVec_mulVec]
    have hCB : Ring.inverse B * B = 1 := Ring.inverse_mul_cancel B hB_unit
    rw [hCB]
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hij : i ≠ j := fun h => hji h.symm
      simp [hij]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hU_mulVec : U.mulVec unitVec =
      fun i => t i + ((Ring.inverse B).mulVec r) i := by
    funext i
    calc
      (U.mulVec unitVec) i =
          (((Ring.inverse B) * desc).mulVec unitVec) i := rfl
      _ = ((Ring.inverse B).mulVec (desc.mulVec unitVec)) i := by
        rw [← Matrix.mulVec_mulVec]
      _ = ((Ring.inverse B).mulVec w) i := rfl
      _ = ((Ring.inverse B).mulVec (B.mulVec t + r)) i := by rw [hw_eq]
      _ = ((Ring.inverse B).mulVec (B.mulVec t) +
            (Ring.inverse B).mulVec r) i := by rw [Matrix.mulVec_add]
      _ = (t + (Ring.inverse B).mulVec r) i := by rw [hCb]
      _ = t i + ((Ring.inverse B).mulVec r) i := rfl
  refine ⟨hB_unit, ?_, ?_⟩
  · intro i d m k
    rw [hU_mulVec]
    change coefPow (t i + ((Ring.inverse B).mulVec r) i) d m k 0 = _
    rw [hadd_coeff, hCr0 i d m k, add_zero, ht0]
  · intro i d m k
    rw [hU_mulVec]
    change coefPow (t i + ((Ring.inverse B).mulVec r) i) d m k 1 = _
    rw [hadd_coeff, hCr1 i d m k, add_zero, ht1]

end HodgeAtoms
