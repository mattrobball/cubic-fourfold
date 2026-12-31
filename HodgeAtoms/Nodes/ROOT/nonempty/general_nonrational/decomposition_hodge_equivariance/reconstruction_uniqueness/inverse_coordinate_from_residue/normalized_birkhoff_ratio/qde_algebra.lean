module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative

public noncomputable section

open TauCeti
open Classical

namespace HodgeAtoms

set_option quotPrecheck false

local notation "ℙ" => PowerSeries (LaurentSeries ℂ)

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The derivation package for a right derivation of the completed bulk ring whose values at the
origin vanish: the normalized ratio `U = B⁻¹ desc` intertwines the connection in the sense of
`ref`, and satisfies the gauge-transformed quantum differential equation whenever `desc` does. -/
theorem originRatio_intertwines_and_solves
    {K D : Type} [Fintype K] [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (desc potential cup : Matrix K K 𝒮(p, e, ℙ))
    (δ ρ : 𝒮(p, e, ℙ) → 𝒮(p, e, ℙ)) :
    let Z := ℙ
    let R := 𝒮(p, e, Z)
    let originPow (a : R) : R :=
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z) ((a.coeff 0).coeff 0))
    let constR (c : Z) : R :=
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z) c)
    let zinv : R := constR PowerSeries.X
    (hδ_add : ∀ a b : R, δ (a + b) = δ a + δ b) →
    (hδ_zero : δ 0 = 0) →
    (hδ_one : δ 1 = 0) →
    (hδ_mul : ∀ x y : R, δ (x * y) = x * δ y + δ x * ρ y) →
    (hδ_origin : ∀ a : R, δ (originPow a) = 0) →
    (hBU : IsUnit (desc.map originPow)) →
    (hdescU : IsUnit desc) →
    (hcomm : cup * desc.map originPow = desc.map originPow * cup) →
    let B := desc.map originPow
    let U := Ring.inverse B * desc
    (∀ v : K → R,
      let ref (w : K → R) (i : K) := δ (w i) + zinv * cup.mulVec w i
      U.mulVec ((Ring.inverse desc).mulVec (ref (desc.mulVec v))) = ref (U.mulVec v)) ∧
    ((desc.map δ + (cup * desc).map (fun a => zinv * a) =
        (desc * (cup + potential.map δ)).map (fun a => zinv * a)) →
      (U.map δ + (cup * U).map (fun a => zinv * a) =
        (U * (cup + potential.map δ)).map (fun a => zinv * a))) := by
  intro Z R originPow constR zinv hδ_add hδ_zero hδ_one hδ_mul hδ_origin hBU hdescU hcomm B U
  have hBB1 : B * Ring.inverse B = 1 := Ring.mul_inverse_cancel B hBU
  have hB1B : Ring.inverse B * B = 1 := Ring.inverse_mul_cancel B hBU
  have hdescinv : desc * Ring.inverse desc = 1 := Ring.mul_inverse_cancel desc hdescU
  have hσn : ∀ (n : ℕ) (z : Z), ((AlgHom.id Z Z) ^ n) z = z := by
    intro n
    induction n with
    | zero => intro z; rw [pow_zero]; rfl
    | succ n ih => intro z; rw [pow_succ, AlgHom.mul_apply, AlgHom.id_apply, ih]
  have hC_central : ∀ (z : Z) (x : TauCeti.SuperMvPowerSeries p (AlgHom.id Z Z)),
      x * TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z) z
        = TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z) z * x := by
    intro z x
    ext J
    rw [TauCeti.SuperMvPowerSeries.coeff_mul_C, TauCeti.SuperMvPowerSeries.coeff_C_mul,
      hσn, mul_comm]
  have hconst_central : ∀ (c : Z) (x : R), constR c * x = x * constR c := by
    intro c x
    apply TauCeti.NovikovSeries.ext
    intro d
    change TauCeti.NovikovSeries.coeff (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z) c) * x) d =
      TauCeti.NovikovSeries.coeff (x * TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z) c)) d
    rw [TauCeti.NovikovSeries.coeff_single_zero_mul,
      TauCeti.NovikovSeries.coeff_mul_single_zero]
    exact (hC_central c (TauCeti.NovikovSeries.coeff x d)).symm
  have hzinv_comm : ∀ x : R, zinv * x = x * zinv := fun x =>
    hconst_central PowerSeries.X x
  have hzinv_assoc : ∀ x y : R, zinv * (x * y) = x * (zinv * y) := by
    intro x y
    rw [← mul_assoc, hzinv_comm x, mul_assoc]
  have hzinv_pull : ∀ x y : R, x * (zinv * y) = zinv * (x * y) := by
    intro x y
    rw [hzinv_comm y, ← mul_assoc, ← hzinv_comm (x * y)]
  have hcomm' : cup * Ring.inverse B = Ring.inverse B * cup := by
    have hleft : Ring.inverse B * (B * cup) = cup := by
      rw [← Matrix.mul_assoc, hB1B, Matrix.one_mul]
    have hright : (cup * B) * Ring.inverse B = cup := by
      rw [Matrix.mul_assoc, hBB1, Matrix.mul_one]
    calc cup * Ring.inverse B
        = (Ring.inverse B * (B * cup)) * Ring.inverse B := by rw [hleft]
    _ = (Ring.inverse B * (cup * B)) * Ring.inverse B := by rw [← hcomm]
    _ = Ring.inverse B * ((cup * B) * Ring.inverse B) := by rw [Matrix.mul_assoc]
    _ = Ring.inverse B * cup := by rw [hright]
  have hδ_finsum : ∀ (s : Finset K) (f : K → R),
      δ (∑ l ∈ s, f l) = ∑ l ∈ s, δ (f l) := by
    intro s f
    induction s using Finset.induction with
    | empty => simpa using hδ_zero
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hδ_add, ih]
  have hdB0 : ∀ i j, δ (B i j) = 0 := by
    intro i j
    have h : B i j = originPow (desc i j) := rfl
    rw [h]
    exact hδ_origin _
  have hd1 : Matrix.map (1 : Matrix K K R) δ = 0 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.map_apply, Matrix.one_apply]
    by_cases h : i = j
    · subst h; rw [if_pos rfl, hδ_one]; rfl
    · rw [if_neg h, hδ_zero]; rfl
  have hdB'_entry : ∀ i j, δ ((B * Ring.inverse B) i j)
      = (B * Matrix.map (Ring.inverse B) δ) i j := by
    intro i j
    simp only [Matrix.mul_apply]
    rw [hδ_finsum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hδ_mul, hdB0 i l, zero_mul, add_zero]
    rfl
  have hBB0 : B * Matrix.map (Ring.inverse B) δ = 0 := by
    have h1 : Matrix.map (B * Ring.inverse B) δ = Matrix.map (1 : Matrix K K R) δ :=
      congrArg (fun M : Matrix K K R => Matrix.map M δ) hBB1
    rw [hd1] at h1
    apply Matrix.ext
    intro i j
    have h2 := congrArg (fun M : Matrix K K R => M i j) h1
    simp only [Matrix.map_apply] at h2
    rw [hdB'_entry] at h2
    exact h2
  have hdB' : Matrix.map (Ring.inverse B) δ = 0 := by
    have hBB0' : Matrix.map (Ring.inverse B) δ
        = Ring.inverse B * (B * Matrix.map (Ring.inverse B) δ) := by
      rw [← Matrix.mul_assoc, hB1B, Matrix.one_mul]
    rw [hBB0', hBB0, Matrix.mul_zero]
  have hdB'0 : ∀ i j, δ (Ring.inverse B i j) = 0 := by
    intro i j
    have h := congrArg (fun M : Matrix K K R => M i j) hdB'
    simpa using h
  have hmap_mul_left : ∀ (A M : Matrix K K R),
      (A * M).map (fun a => zinv * a) = A * M.map (fun a => zinv * a) := by
    intro A M
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact hzinv_assoc (A i l) (M l j)
  have hUmap_zinv : U.map (fun a => zinv * a)
      = Ring.inverse B * desc.map (fun a => zinv * a) := by
    apply Matrix.ext
    intro i j
    show zinv * ((Ring.inverse B * desc) i j)
      = (Ring.inverse B * desc.map (fun a => zinv * a)) i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.map_apply]
    exact hzinv_assoc (Ring.inverse B i l) (desc l j)
  have hUmapδ : U.map δ = Ring.inverse B * desc.map δ := by
    apply Matrix.ext
    intro i j
    show δ ((Ring.inverse B * desc) i j) = (Ring.inverse B * desc.map δ) i j
    rw [Matrix.mul_apply, Matrix.mul_apply, hδ_finsum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hδ_mul, hdB'0 i l, zero_mul, add_zero, Matrix.map_apply]
  have hsolveU : (desc.map δ + (cup * desc).map (fun a => zinv * a) =
        (desc * (cup + potential.map δ)).map (fun a => zinv * a)) →
      (U.map δ + (cup * U).map (fun a => zinv * a) =
        (U * (cup + potential.map δ)).map (fun a => zinv * a)) := by
    intro hsd
    let C := cup + potential.map δ
    have hUC : (U * C).map (fun a => zinv * a)
        = U * C.map (fun a => zinv * a) := hmap_mul_left U C
    have hcupC : (cup * U).map (fun a => zinv * a)
        = cup * U.map (fun a => zinv * a) := hmap_mul_left cup U
    have hdc : (desc * C).map (fun a => zinv * a)
        = desc * C.map (fun a => zinv * a) := hmap_mul_left desc C
    have hcd : (cup * desc).map (fun a => zinv * a)
        = cup * desc.map (fun a => zinv * a) := hmap_mul_left cup desc
    calc U.map δ + (cup * U).map (fun a => zinv * a)
        = Ring.inverse B * desc.map δ
            + (cup * U).map (fun a => zinv * a) := by rw [hUmapδ]
    _ = Ring.inverse B * desc.map δ
            + Ring.inverse B * ((cup * desc).map (fun a => zinv * a)) := by
          congr 1
          rw [hcupC, hUmap_zinv, hcd, ← Matrix.mul_assoc, hcomm', Matrix.mul_assoc]
    _ = Ring.inverse B * (desc.map δ
            + (cup * desc).map (fun a => zinv * a)) := by
          rw [Matrix.mul_add]
    _ = Ring.inverse B * ((desc * C).map (fun a => zinv * a)) := by rw [hsd]
    _ = Ring.inverse B * (desc * C.map (fun a => zinv * a)) := by rw [hdc]
    _ = (U * C).map (fun a => zinv * a) := by
          rw [hUC, ← Matrix.mul_assoc]
  refine ⟨?_, hsolveU⟩
  intro v
  change U.mulVec ((Ring.inverse desc).mulVec
      (fun i => δ ((desc.mulVec v) i) + zinv * cup.mulVec (desc.mulVec v) i))
    = fun i => δ ((U.mulVec v) i) + zinv * cup.mulVec (U.mulVec v) i
  funext j
  have hUU : U.mulVec v = (Ring.inverse B).mulVec (desc.mulVec v) := by
    show (Ring.inverse B * desc).mulVec v = _
    rw [← Matrix.mulVec_mulVec]
  have hUinv : U * Ring.inverse desc = Ring.inverse B := by
    show (Ring.inverse B * desc) * Ring.inverse desc = _
    rw [Matrix.mul_assoc, hdescinv, Matrix.mul_one]
  rw [Matrix.mulVec_mulVec, hUinv]
  show (∑ l, Ring.inverse B j l *
      (δ ((desc.mulVec v) l) + zinv * cup.mulVec (desc.mulVec v) l))
    = δ ((U.mulVec v) j) + zinv * cup.mulVec (U.mulVec v) j
  have hsplit : ∑ l, Ring.inverse B j l *
        (δ ((desc.mulVec v) l) + zinv * cup.mulVec (desc.mulVec v) l)
      = ∑ l, Ring.inverse B j l * δ ((desc.mulVec v) l)
        + ∑ l, Ring.inverse B j l * (zinv * cup.mulVec (desc.mulVec v) l) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => mul_add _ _ _
  rw [hsplit]
  have hδ_mulVec : ∀ (w : K → R), δ (((Ring.inverse B).mulVec w) j)
      = ∑ l, Ring.inverse B j l * δ (w l) := by
    intro w
    show δ (∑ l, Ring.inverse B j l * w l)
      = ∑ l, Ring.inverse B j l * δ (w l)
    rw [hδ_finsum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hδ_mul, hdB'0 j l, zero_mul, add_zero]
  have hpoint : δ ((U.mulVec v) j)
      = ∑ l, Ring.inverse B j l * δ ((desc.mulVec v) l) := by
    rw [hUU]
    exact hδ_mulVec (desc.mulVec v)
  have hcup : ∑ l, Ring.inverse B j l
        * (zinv * cup.mulVec (desc.mulVec v) l)
      = zinv * cup.mulVec (U.mulVec v) j := by
    have h2 : ∑ l, Ring.inverse B j l
          * (zinv * cup.mulVec (desc.mulVec v) l)
        = zinv * ((Ring.inverse B).mulVec (cup.mulVec (desc.mulVec v))) j := by
      change ∑ l, Ring.inverse B j l * (zinv * cup.mulVec (desc.mulVec v) l)
        = zinv * ∑ l, Ring.inverse B j l * cup.mulVec (desc.mulVec v) l
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact hzinv_pull (Ring.inverse B j l) (cup.mulVec (desc.mulVec v) l)
    have h3 : ((Ring.inverse B).mulVec (cup.mulVec (desc.mulVec v))) j
        = cup.mulVec (U.mulVec v) j := by
      rw [Matrix.mulVec_mulVec, hcomm'.symm, ← Matrix.mulVec_mulVec, ← hUU]
    rw [h2, h3]
  rw [hpoint, hcup]

/-- The bulk derivative `∂/∂p_i` on the completed bulk ring over `PowerSeries (LaurentSeries ℂ)`
is a right derivation twisted by the parity twist in an odd variable, and vanishes on origin
terms. -/
theorem rpow_bulkD_derivation_axioms
    {K D : Type} [Fintype K] [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (i : K) :
    let Z := ℙ
    let R := 𝒮(p, e, Z)
    let bulkD (a : R) : R :=
      ⟨fun d => TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id Z Z) i (a.coeff d),
        fun t => (a.finite_lt t).subset fun d hd =>
          ⟨fun hz => hd.1 (by rw [hz]; exact map_zero _), hd.2⟩⟩
    let τ (a : R) : R :=
      ⟨fun d => TauCeti.SuperMvPowerSeries.twist p (AlgHom.id Z Z) (a.coeff d),
        fun t => (a.finite_lt t).subset fun d hd =>
          ⟨fun hz => hd.1 (by rw [hz]; exact map_zero _), hd.2⟩⟩
    let originPow (a : R) : R :=
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z) ((a.coeff 0).coeff 0))
    let ρ : R → R := if p i = 1 then τ else id
    (∀ a b : R, bulkD (a + b) = bulkD a + bulkD b) ∧
    bulkD 0 = 0 ∧
    bulkD 1 = 0 ∧
    (∀ x y : R, bulkD (x * y) = x * bulkD y + bulkD x * ρ y) ∧
    (∀ a : R, bulkD (originPow a) = 0) := by
  intro Z R bulkD τ originPow ρ
  have hρ : ρ = if p i = 1 then τ else id := rfl
  have hτ_coeff : ∀ (a : R) (d : D),
      (τ a).coeff d = TauCeti.SuperMvPowerSeries.twist p (AlgHom.id Z Z) (a.coeff d) :=
    fun _ _ => rfl
  have hpar : ∀ a : ZMod 2, a = 0 ∨ a = 1 := fun a => by revert a; decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    apply TauCeti.NovikovSeries.ext
    intro d
    show TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id Z Z) i ((a + b).coeff d) = _
    rw [TauCeti.NovikovSeries.coeff_add, map_add,
      TauCeti.NovikovSeries.coeff_add]
  · apply TauCeti.NovikovSeries.ext
    intro d
    show TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id Z Z) i ((0 : R).coeff d) = _
    rw [TauCeti.NovikovSeries.coeff_zero, map_zero]
  · classical
    apply TauCeti.NovikovSeries.ext
    intro d
    show TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id Z Z) i ((1 : R).coeff d)
      = (0 : R).coeff d
    rw [TauCeti.NovikovSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl, TauCeti.SuperMvPowerSeries.pderiv_one,
        TauCeti.NovikovSeries.coeff_zero]
    · rw [if_neg hd, map_zero, TauCeti.NovikovSeries.coeff_zero]
  · intro x y
    apply TauCeti.NovikovSeries.ext
    intro d
    show TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id Z Z) i ((x * y).coeff d) = _
    set s := (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset with hs
    have hs_prop : ∀ q ∈ s, q.1 + q.2 = d :=
      fun q hq => ((Set.Finite.mem_toFinset _).1 hq).1
    have hs_mem : ∀ u v, u + v = d → x.coeff u ≠ 0 → y.coeff v ≠ 0 → (u, v) ∈ s := by
      intro u v huv hu hv
      exact (Set.Finite.mem_toFinset _).2 ⟨huv, hu, hv⟩
    rw [TauCeti.NovikovSeries.coeff_mul_eq_sum hs_prop hs_mem, map_sum,
      TauCeti.NovikovSeries.coeff_add,
      TauCeti.NovikovSeries.coeff_mul_eq_sum (s := s) hs_prop ?_,
      TauCeti.NovikovSeries.coeff_mul_eq_sum (s := s) hs_prop ?_,
      ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun q hq => ?_
      rcases hpar (p i) with hγ | hγ
      · have hn : ¬ p i = 1 := by rw [hγ]; decide
        rw [hρ, if_neg hn]
        exact TauCeti.SuperMvPowerSeries.pderiv_mul_of_even hγ _ _
      · rw [hρ, if_pos hγ, hτ_coeff]
        exact TauCeti.SuperMvPowerSeries.pderiv_mul_of_odd hγ _ _
    · intro u v huv hu hv
      have h1 : x.coeff u ≠ 0 := by
        intro h0
        apply hu
        show TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id Z Z) i (x.coeff u) = 0
        rw [h0]
        exact map_zero _
      have h2 : y.coeff v ≠ 0 := by
        intro h0
        apply hv
        by_cases hp1 : p i = 1
        · rw [hρ, if_pos hp1, hτ_coeff, h0]
          exact map_zero _
        · rw [hρ, if_neg hp1]
          exact h0
      exact hs_mem u v huv h1 h2
    · intro u v huv hu hv
      have h2 : y.coeff v ≠ 0 := by
        intro h0
        apply hv
        show TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id Z Z) i (y.coeff v) = 0
        rw [h0]
        exact map_zero _
      exact hs_mem u v huv hu h2
  · classical
    intro a
    apply TauCeti.NovikovSeries.ext
    intro d
    show TauCeti.SuperMvPowerSeries.pderiv p (AlgHom.id Z Z) i
      ((TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
          ((a.coeff 0).coeff 0))).coeff d) = (0 : R).coeff d
    rw [TauCeti.NovikovSeries.coeff_single, Pi.single_apply]
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl, TauCeti.SuperMvPowerSeries.pderiv_C,
        TauCeti.NovikovSeries.coeff_zero]
    · rw [if_neg hd, map_zero, TauCeti.NovikovSeries.coeff_zero]

/-- The logarithmic derivative along a curve character `χ` on the completed bulk ring over
`PowerSeries (LaurentSeries ℂ)` is a derivation and vanishes on origin terms. -/
theorem rpow_logD_derivation_axioms
    {K D : Type} [Fintype K] [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ) (χ : D →+ ℂ) :
    let Z := ℙ
    let R := 𝒮(p, e, Z)
    let logD (a : R) : R :=
      ⟨fun d => TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
        (PowerSeries.C (HahnSeries.C (χ d))) * a.coeff d,
        fun t => (a.finite_lt t).subset fun d hd =>
          ⟨fun hz => hd.1 (by rw [hz, mul_zero]), hd.2⟩⟩
    let originPow (a : R) : R :=
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z) ((a.coeff 0).coeff 0))
    (∀ a b : R, logD (a + b) = logD a + logD b) ∧
    logD 0 = 0 ∧
    logD 1 = 0 ∧
    (∀ x y : R, logD (x * y) = x * logD y + logD x * y) ∧
    (∀ a : R, logD (originPow a) = 0) := by
  intro Z R logD originPow
  have hσn : ∀ (n : ℕ) (z : Z), ((AlgHom.id Z Z) ^ n) z = z := by
    intro n
    induction n with
    | zero => intro z; rw [pow_zero]; rfl
    | succ n ih => intro z; rw [pow_succ, AlgHom.mul_apply, AlgHom.id_apply, ih]
  have hC_central : ∀ (z : Z) (x : TauCeti.SuperMvPowerSeries p (AlgHom.id Z Z)),
      x * TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z) z
        = TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z) z * x := by
    intro z x
    ext J
    rw [TauCeti.SuperMvPowerSeries.coeff_mul_C, TauCeti.SuperMvPowerSeries.coeff_C_mul,
      hσn, mul_comm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    apply TauCeti.NovikovSeries.ext
    intro d
    show TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
      (PowerSeries.C (HahnSeries.C (χ d))) * (a + b).coeff d = _
    rw [TauCeti.NovikovSeries.coeff_add, mul_add,
      TauCeti.NovikovSeries.coeff_add]
  · apply TauCeti.NovikovSeries.ext
    intro d
    show TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
      (PowerSeries.C (HahnSeries.C (χ d))) * (0 : R).coeff d = _
    rw [TauCeti.NovikovSeries.coeff_zero, mul_zero]
  · classical
    apply TauCeti.NovikovSeries.ext
    intro d
    show TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
      (PowerSeries.C (HahnSeries.C (χ d))) * (1 : R).coeff d = (0 : R).coeff d
    rw [TauCeti.NovikovSeries.coeff_one]
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl]
      have hχ0 : χ (0 : D) = 0 := map_zero χ
      rw [hχ0, map_zero, map_zero, map_zero, zero_mul,
        TauCeti.NovikovSeries.coeff_zero]
    · rw [if_neg hd, mul_zero, TauCeti.NovikovSeries.coeff_zero]
  · intro x y
    apply TauCeti.NovikovSeries.ext
    intro d
    show TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
      (PowerSeries.C (HahnSeries.C (χ d))) * (x * y).coeff d = _
    set s := (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset with hs
    have hs_prop : ∀ q ∈ s, q.1 + q.2 = d :=
      fun q hq => ((Set.Finite.mem_toFinset _).1 hq).1
    have hs_mem : ∀ u v, u + v = d → x.coeff u ≠ 0 → y.coeff v ≠ 0 → (u, v) ∈ s := by
      intro u v huv hu hv
      exact (Set.Finite.mem_toFinset _).2 ⟨huv, hu, hv⟩
    rw [TauCeti.NovikovSeries.coeff_mul_eq_sum hs_prop hs_mem, Finset.mul_sum,
      TauCeti.NovikovSeries.coeff_add,
      TauCeti.NovikovSeries.coeff_mul_eq_sum (s := s) hs_prop ?_,
      TauCeti.NovikovSeries.coeff_mul_eq_sum (s := s) hs_prop ?_,
      ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hqd : q.1 + q.2 = d := hs_prop q hq
      have hχ : χ d = χ q.1 + χ q.2 := by
        rw [← hqd, map_add]
      have hC : TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
            (PowerSeries.C (HahnSeries.C (χ d)))
          = TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
              (PowerSeries.C (HahnSeries.C (χ q.1)))
            + TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
              (PowerSeries.C (HahnSeries.C (χ q.2))) := by
        rw [hχ, map_add, map_add, map_add]
      show TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
            (PowerSeries.C (HahnSeries.C (χ d)))
            * (x.coeff q.1 * y.coeff q.2)
          = x.coeff q.1 * (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
              (PowerSeries.C (HahnSeries.C (χ q.2))) * y.coeff q.2)
            + TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
              (PowerSeries.C (HahnSeries.C (χ q.1))) * x.coeff q.1
              * y.coeff q.2
      rw [hC, add_mul, ← mul_assoc,
        (hC_central _ (x.coeff q.1)).symm, mul_assoc,
        ← mul_assoc (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
          (PowerSeries.C (HahnSeries.C (χ q.2)))),
        (hC_central _ (x.coeff q.1)).symm, mul_assoc,
        ← mul_assoc (x.coeff q.1)
          (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
            (PowerSeries.C (HahnSeries.C (χ q.1)))),
        hC_central _ (x.coeff q.1)]
      exact add_comm _ _
    · intro u v huv hu hv
      refine hs_mem u v huv ?_ hv
      intro h0
      apply hu
      show TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
        (PowerSeries.C (HahnSeries.C (χ u))) * x.coeff u = 0
      rw [h0, mul_zero]
    · intro u v huv hu hv
      refine hs_mem u v huv hu ?_
      intro h0
      apply hv
      show TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
        (PowerSeries.C (HahnSeries.C (χ v))) * y.coeff v = 0
      rw [h0, mul_zero]
  · classical
    intro a
    apply TauCeti.NovikovSeries.ext
    intro d
    show TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
      (PowerSeries.C (HahnSeries.C (χ d)))
      * (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p (AlgHom.id Z Z)
          ((a.coeff 0).coeff 0))).coeff d = (0 : R).coeff d
    rw [TauCeti.NovikovSeries.coeff_single, Pi.single_apply]
    by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl]
      have hχ0 : χ (0 : D) = 0 := map_zero χ
      rw [hχ0, map_zero, map_zero, map_zero, zero_mul,
        TauCeti.NovikovSeries.coeff_zero]
    · rw [if_neg hd, mul_zero, TauCeti.NovikovSeries.coeff_zero]

end HodgeAtoms

