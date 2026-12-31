module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Finset.MulAntidiagonal
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section
open TauCeti
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

local notation "ℙ" => PowerSeries (LaurentSeries ℂ)
local notation "Lap" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Apply an additive map of coefficient rings to the coefficients of a supercommuting power
series. -/
noncomputable def superMvMapCoeff {K : Type} [LinearOrder K] (p : K → ZMod 2)
    {A B : Type} [CommRing A] [CommRing B] (f : A →+ B) :
    TauCeti.SuperMvPowerSeries p (AlgHom.id A A) →+
      TauCeti.SuperMvPowerSeries p (AlgHom.id B B) :=
  { toFun := fun x =>
      { coeff := fun m => f (x.coeff m)
        coeff_eq_zero_of_not_oddSquarefree := fun {m} hm => by
          rw [x.coeff_eq_zero_of_not_oddSquarefree hm, map_zero] }
    map_zero' := by
      apply TauCeti.SuperMvPowerSeries.ext
      funext m
      change f ((0 : TauCeti.SuperMvPowerSeries p (AlgHom.id A A)).coeff m) =
        (0 : TauCeti.SuperMvPowerSeries p (AlgHom.id B B)).coeff m
      rw [TauCeti.SuperMvPowerSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero,
        map_zero]
    map_add' := fun x y => by
      apply TauCeti.SuperMvPowerSeries.ext
      funext m
      change f ((x + y).coeff m) = f (x.coeff m) + f (y.coeff m)
      rw [TauCeti.SuperMvPowerSeries.coeff_add, map_add] }

/-- Apply an additive map of coefficient rings to the coefficients of a Novikov series. -/
noncomputable def novMapCoeff {K D : Type} [LinearOrder K] [AddCommMonoid D] (p : K → ZMod 2)
    (e : D →+ ℝ) {A B : Type} [CommRing A] [CommRing B] (f : A →+ B) :
    𝒮(p,e,A) →+ 𝒮(p,e,B) :=
  { toFun := fun x =>
      { coeff := fun d => superMvMapCoeff p f (x.coeff d)
        finite_lt := fun C => (x.finite_lt C).subset fun d hd =>
          ⟨fun h => hd.1 (by rw [h]; exact map_zero (superMvMapCoeff p f)), hd.2⟩ }
    map_zero' := by
      apply TauCeti.NovikovSeries.ext
      intro d
      change superMvMapCoeff p f ((0 : 𝒮(p,e,A)).coeff d) =
        (0 : 𝒮(p,e,B)).coeff d
      rw [TauCeti.NovikovSeries.coeff_zero, TauCeti.NovikovSeries.coeff_zero, map_zero]
    map_add' := fun x y => by
      apply TauCeti.NovikovSeries.ext
      intro d
      change superMvMapCoeff p f ((x + y).coeff d) =
        superMvMapCoeff p f (x.coeff d) + superMvMapCoeff p f (y.coeff d)
      rw [TauCeti.NovikovSeries.coeff_add, map_add] }

/-- Coefficientwise application of additive maps is compatible with multiplication when the
second factor is constant with respect to the coefficient map. -/
theorem superMvMapCoeff_mul_of_pred {K : Type} [LinearOrder K] {p : K → ZMod 2}
    {A B : Type} [CommRing A] [CommRing B] (f g : A →+ B) (P : A → Prop)
    (hbase : ∀ X Y : A, P Y → f (X * Y) = f X * g Y)
    (X Y : TauCeti.SuperMvPowerSeries p (AlgHom.id A A))
    (hY : ∀ m, P (Y.coeff m)) :
    superMvMapCoeff p f (X * Y) =
      superMvMapCoeff p f X * superMvMapCoeff p g Y := by
  apply TauCeti.SuperMvPowerSeries.ext
  funext m
  by_cases hm : TauCeti.OddSquarefree p m
  · change f ((X * Y).coeff m) =
      ((superMvMapCoeff p f X) * (superMvMapCoeff p g Y)).coeff m
    rw [TauCeti.SuperMvPowerSeries.coeff_mul X Y hm,
      TauCeti.SuperMvPowerSeries.coeff_mul (superMvMapCoeff p f X)
        (superMvMapCoeff p g Y) hm]
    rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hσ : ∀ (t : ℕ), (AlgHom.id A A) ^ t = AlgHom.id A A := fun t => one_pow _
    have hσB : ∀ (t : ℕ), (AlgHom.id B B) ^ t = AlgHom.id B B := fun t => one_pow _
    rw [hσ, hσB]
    change f (((-1 : ℤˣ) ^ TauCeti.koszulExponent p r.1 r.2) •
        ((AlgHom.id A A) ((X.coeff r.1) * (Y.coeff r.2)))) =
      ((-1 : ℤˣ) ^ TauCeti.koszulExponent p r.1 r.2) •
        (f (X.coeff r.1) * g (Y.coeff r.2))
    rw [AlgHom.id_apply]
    simp only [Units.smul_def, map_zsmul]
    rw [hbase (X.coeff r.1) (Y.coeff r.2) (hY r.2)]
  · change f ((X * Y).coeff m) =
      ((superMvMapCoeff p f X) * (superMvMapCoeff p g Y)).coeff m
    rw [TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree (X * Y) hm,
      TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm, map_zero]

/-- Coefficientwise application of additive maps is compatible with Novikov multiplication when
the second factor is constant coefficientwise with respect to the coefficient map. -/
theorem novMapCoeff_mul_of_pred {K D : Type} [LinearOrder K] [AddCommMonoid D]
    {p : K → ZMod 2} (e : D →+ ℝ)
    {A B : Type} [CommRing A] [CommRing B] (f g : A →+ B) (P : A → Prop)
    (hbase : ∀ X Y : A, P Y → f (X * Y) = f X * g Y)
    (x y : 𝒮(p,e,A)) (hY : ∀ d m, P ((y.coeff d).coeff m)) :
    novMapCoeff p e f (x * y) = novMapCoeff p e f x * novMapCoeff p e g y := by
  apply TauCeti.NovikovSeries.ext
  intro d
  change superMvMapCoeff p f ((x * y).coeff d) =
    ((novMapCoeff p e f x) * (novMapCoeff p e g y)).coeff d
  have hs_prop : ∀ q ∈ (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset,
      q.1 + q.2 = d := fun q hq => ((Set.Finite.mem_toFinset _).mp hq).1
  have hs_mem_x : ∀ u v, u + v = d → x.coeff u ≠ 0 → y.coeff v ≠ 0 →
      (u, v) ∈ (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset :=
    fun u v huv hu hv => (Set.Finite.mem_toFinset _).mpr ⟨huv, hu, hv⟩
  have hs_mem_mapped : ∀ u v, u + v = d →
      (novMapCoeff p e f x).coeff u ≠ 0 → (novMapCoeff p e g y).coeff v ≠ 0 →
      (u, v) ∈ (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset := by
    intro u v huv hu hv
    refine hs_mem_x u v huv ?_ ?_
    · intro h0
      apply hu
      change superMvMapCoeff p f (x.coeff u) = 0
      rw [h0, map_zero]
    · intro h0
      apply hv
      change superMvMapCoeff p g (y.coeff v) = 0
      rw [h0, map_zero]
  rw [TauCeti.NovikovSeries.coeff_mul_eq_sum hs_prop hs_mem_x,
    TauCeti.NovikovSeries.coeff_mul_eq_sum hs_prop hs_mem_mapped, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  change superMvMapCoeff p f (x.coeff q.1 * y.coeff q.2) =
    superMvMapCoeff p f (x.coeff q.1) * superMvMapCoeff p g (y.coeff q.2)
  exact superMvMapCoeff_mul_of_pred (p := p) f g P hbase (x.coeff q.1) (y.coeff q.2) (hY q.2)

/-- Multiplication in the inverse-loop power ring corresponds, at fixed loop degree, to
multiplication in the negative-loop Laurent ring when the second factor has only degree zero. -/
theorem expansion_mul_right_const
    {K D : Type} [Fintype K] [LinearOrder K] [AddCommMonoid D]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (x y : 𝒮(p,e,Lap)) (xPow yPow : 𝒮(p,e,ℙ))
    (hx : ∀ (d : D) (m : K →₀ ℕ) (k z : ℤ),
      ((((x.coeff d).coeff m).coeff k).coeff z) =
        if z ≤ 0 then (PowerSeries.coeff (-z).toNat ((xPow.coeff d).coeff m)).coeff k else 0)
    (hy : ∀ (d : D) (m : K →₀ ℕ) (k z : ℤ),
      ((((y.coeff d).coeff m).coeff k).coeff z) =
        if z ≤ 0 then (PowerSeries.coeff (-z).toNat ((yPow.coeff d).coeff m)).coeff k else 0)
    (hyPow : ∀ (d : D) (m : K →₀ ℕ) (k : ℤ) (n : ℕ), 0 < n →
      (PowerSeries.coeff n ((yPow.coeff d).coeff m)).coeff k = 0) :
    ∀ (d : D) (m : K →₀ ℕ) (k z : ℤ),
      ((((x * y).coeff d).coeff m).coeff k).coeff z =
        if z ≤ 0 then (PowerSeries.coeff (-z).toNat (((xPow * yPow).coeff d).coeff m)).coeff k else 0 := by
  let lf (z : ℤ) : LaurentPolynomial ℂ →+ ℂ :=
    { toFun := fun a => a.coeff z
      map_zero' := by simp
      map_add' := fun a b => by simp }
  let lz (z : ℤ) : Lap →+ LaurentSeries ℂ :=
    { toFun := fun a => a.map (lf z)
      map_zero' := by
        apply HahnSeries.ext
        funext k
        rw [HahnSeries.map_coeff]
        exact (lf z).map_zero
      map_add' := fun a b => by rw [HahnSeries.map_add] }
  have hahn_base : ∀ (z : ℤ) (X Y : Lap),
      (∀ k z', z' ≠ 0 → (Y.coeff k).coeff z' = 0) →
      lz z (X * Y) = lz z X * lz 0 Y := by
    intro z X Y hY
    apply HahnSeries.ext
    funext k
    change ((X * Y).map (lf z)).coeff k =
      ((X.map (lf z)) * (Y.map (lf 0))).coeff k
    rw [HahnSeries.map_coeff, HahnSeries.coeff_mul, map_sum, HahnSeries.coeff_mul]
    have hsubX : (X.map (lf z)).support ⊆ X.support := by
      intro a ha
      simp only [HahnSeries.mem_support, HahnSeries.map_coeff] at ha ⊢
      intro h0
      exact ha (by rw [h0, map_zero])
    have hsubY : (Y.map (lf 0)).support ⊆ Y.support := by
      intro a ha
      simp only [HahnSeries.mem_support, HahnSeries.map_coeff] at ha ⊢
      intro h0
      exact ha (by rw [h0, map_zero])
    let small := Finset.antidiagonal (X.map (lf z)).isPWO_support
      (Y.map (lf 0)).isPWO_support k
    let big := Finset.antidiagonal X.isPWO_support Y.isPWO_support k
    have hsub : small ⊆ big := fun x hx =>
      Finset.antidiagonal_mono_left hsubX (Finset.antidiagonal_mono_right hsubY hx)
    have hbase_laurent : ∀ (P Q : LaurentPolynomial ℂ),
        (∀ z', z' ≠ 0 → Q.coeff z' = 0) →
        lf z (P * Q) = lf z P * lf 0 Q := by
      intro P Q hQ
      have hQconst : Q = LaurentPolynomial.C (Q.coeff 0) := by
        apply LaurentPolynomial.ext
        intro z'
        by_cases hz' : z' = 0
        · subst hz'; simp
        · rw [hQ z' hz', LaurentPolynomial.C_apply, if_neg hz']
      rw [hQconst, mul_comm P (LaurentPolynomial.C (Q.coeff 0))]
      change (LaurentPolynomial.C (Q.coeff 0) * P).coeff z =
        P.coeff z * (LaurentPolynomial.C (Q.coeff 0)).coeff 0
      rw [LaurentPolynomial.coeff_C_mul, LaurentPolynomial.C_apply, if_pos rfl,
        mul_comm (Q.coeff 0) (P.coeff z)]
    have hFG : ∀ ij ∈ small,
        lf z (X.coeff ij.1 * Y.coeff ij.2) =
          (X.map (lf z)).coeff ij.1 * (Y.map (lf 0)).coeff ij.2 := by
      intro ij _
      rw [HahnSeries.map_coeff, HahnSeries.map_coeff]
      exact hbase_laurent (X.coeff ij.1) (Y.coeff ij.2) (hY ij.2)
    have hzero : ∀ ij ∈ big, ij ∉ small →
        lf z (X.coeff ij.1 * Y.coeff ij.2) = 0 := by
      intro ij hij hnot
      have hmem := Finset.mem_antidiagonal.mp hij
      have hformula := hbase_laurent (X.coeff ij.1) (Y.coeff ij.2) (hY ij.2)
      rw [hformula]
      by_cases hx1 : ij.1 ∈ (X.map (lf z)).support
      · have hy2 : ij.2 ∉ (Y.map (lf 0)).support := by
          intro hy
          exact hnot (Finset.mem_antidiagonal.mpr ⟨hx1, hy, hmem.2.2⟩)
        have hy0 : lf 0 (Y.coeff ij.2) = 0 := by
          have hthis := hy2
          simp only [HahnSeries.mem_support, HahnSeries.map_coeff] at hthis
          exact not_not.mp hthis
        rw [hy0, mul_zero]
      · have hx0 : lf z (X.coeff ij.1) = 0 := by
          have hthis := hx1
          simp only [HahnSeries.mem_support, HahnSeries.map_coeff] at hthis
          exact not_not.mp hthis
        rw [hx0, zero_mul]
    exact Eq.trans (Finset.sum_subset hsub hzero).symm (Finset.sum_congr rfl hFG)
  let Ploop : Lap → Prop := fun Y => ∀ k z', z' ≠ 0 → (Y.coeff k).coeff z' = 0
  let lzEval (z : ℤ) : 𝒮(p,e,Lap) →+ 𝒮(p,e,LaurentSeries ℂ) := novMapCoeff p e (lz z)
  have hloop_coeff : ∀ (z : ℤ) (a : 𝒮(p,e,Lap)) (d : D) (m : K →₀ ℕ) (k : ℤ),
      ((((lzEval z a).coeff d).coeff m).coeff k) = (((a.coeff d).coeff m).coeff k).coeff z := by
    intro z a d m k
    rfl
  have hyloop : ∀ (d : D) (m : K →₀ ℕ) (k z' : ℤ), z' ≠ 0 →
      ((((y.coeff d).coeff m).coeff k).coeff z') = 0 := by
    intro d m k z' hz'
    by_cases hzle : z' ≤ 0
    · rw [hy d m k z', if_pos hzle]
      have hpos : 0 < (-z').toNat := by omega
      exact hyPow d m k (-z').toNat hpos
    · rw [hy d m k z', if_neg hzle]
  have hyP : ∀ d m, Ploop ((y.coeff d).coeff m) := by
    intro d m k z' hz'
    exact hyloop d m k z' hz'
  let pf (n : ℕ) : ℙ →+ LaurentSeries ℂ :=
    { toFun := fun a => (PowerSeries.coeff n) a
      map_zero' := by simp
      map_add' := fun a b => by simp }
  let Ppow : ℙ → Prop := fun Y => ∀ j : ℕ, j ≠ 0 → Y.coeff j = 0
  have hbase_pow : ∀ (n : ℕ) (X Y : ℙ), Ppow Y → pf n (X * Y) = pf n X * pf 0 Y := by
    intro n X Y hY
    have hYc : Y = PowerSeries.C (PowerSeries.coeff 0 Y) := by
      apply PowerSeries.ext
      intro j
      by_cases hj : j = 0
      · subst hj; simp
      · rw [PowerSeries.coeff_C, if_neg hj]
        exact hY j hj
    change PowerSeries.coeff n (X * Y) =
      PowerSeries.coeff n X * PowerSeries.coeff 0 Y
    rw [hYc, PowerSeries.coeff_mul_C, PowerSeries.coeff_zero_C]
  have hyPowP : ∀ d m, Ppow ((yPow.coeff d).coeff m) := by
    intro d m j hj
    apply HahnSeries.ext
    funext k
    exact hyPow d m k j (Nat.pos_of_ne_zero hj)
  let powEval (n : ℕ) : 𝒮(p,e,ℙ) →+ 𝒮(p,e,LaurentSeries ℂ) := novMapCoeff p e (pf n)
  have hpow_coeff : ∀ (n : ℕ) (a : 𝒮(p,e,ℙ)) (d : D) (m : K →₀ ℕ) (k : ℤ),
      ((((powEval n a).coeff d).coeff m).coeff k) =
        (PowerSeries.coeff n ((a.coeff d).coeff m)).coeff k := by
    intro n a d m k
    rfl
  have hx_eval : ∀ z : ℤ, lzEval z x =
      if z ≤ 0 then powEval (-z).toNat xPow else 0 := by
    intro z
    by_cases hz : z ≤ 0
    · rw [if_pos hz]
      apply TauCeti.NovikovSeries.ext
      intro d
      apply TauCeti.SuperMvPowerSeries.ext
      funext m
      apply HahnSeries.ext
      funext k
      rw [hloop_coeff, hpow_coeff, hx d m k z, if_pos hz]
    · rw [if_neg hz]
      apply TauCeti.NovikovSeries.ext
      intro d
      apply TauCeti.SuperMvPowerSeries.ext
      funext m
      apply HahnSeries.ext
      funext k
      rw [hloop_coeff, hx d m k z, if_neg hz]
      simp
  have hy_eval : ∀ z : ℤ, lzEval z y =
      if z ≤ 0 then powEval (-z).toNat yPow else 0 := by
    intro z
    by_cases hz : z ≤ 0
    · rw [if_pos hz]
      apply TauCeti.NovikovSeries.ext
      intro d
      apply TauCeti.SuperMvPowerSeries.ext
      funext m
      apply HahnSeries.ext
      funext k
      rw [hloop_coeff, hpow_coeff, hy d m k z, if_pos hz]
    · rw [if_neg hz]
      apply TauCeti.NovikovSeries.ext
      intro d
      apply TauCeti.SuperMvPowerSeries.ext
      funext m
      apply HahnSeries.ext
      funext k
      rw [hloop_coeff, hy d m k z, if_neg hz]
      simp
  have hev_loop : ∀ z : ℤ, lzEval z (x * y) = lzEval z x * lzEval 0 y := by
    intro z
    exact novMapCoeff_mul_of_pred (p := p) e (lz z) (lz 0) Ploop (hahn_base z) x y hyP
  intro d m k z
  by_cases hz : z ≤ 0
  · have hmul : lzEval z (x * y) = powEval (-z).toNat (xPow * yPow) := by
      rw [hev_loop z, hx_eval z, if_pos hz, hy_eval 0, if_pos le_rfl]
      exact (novMapCoeff_mul_of_pred (p := p) e (pf (-z).toNat) (pf 0) Ppow
        (hbase_pow (-z).toNat) xPow yPow hyPowP).symm
    rw [← hloop_coeff z (x * y) d m k, hmul, hpow_coeff, if_pos hz]
  · have hzero : lzEval z (x * y) = 0 := by
      rw [hev_loop z, hx_eval z, if_neg hz, zero_mul]
    rw [← hloop_coeff z (x * y) d m k, hzero, if_neg hz]
    simp

end HodgeAtoms
