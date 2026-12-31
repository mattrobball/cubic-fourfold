module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import TauCeti.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open TauCeti
open scoped Classical BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

local notation "ℙ" => PowerSeries (LaurentSeries ℂ)

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The coefficient of a product of completed signed bulk series at a Novikov class `d` and an
odd-squarefree monomial `m`, as a sum over the Novikov antidiagonal of `d` and the bulk
antidiagonal of `m` with Koszul signs. Non-odd-squarefree monomials give zero. -/
theorem novikov_super_mul_coeff
    {D : Type} [AddCommMonoid D] {Γ : Type} [LinearOrder Γ]
    {Q : Type} [CommRing Q] (par : Γ → ZMod 2) (eproj : D →+ ℝ)
    (x y : TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries par (AlgHom.id Q Q)) _ eproj)
    (d : D) (m : Γ →₀ ℕ) :
    ((x * y).coeff d).coeff m =
      if _hm : OddSquarefree par m then
        ∑ q ∈ (NovikovSeries.finite_setOf_add_eq x y d).toFinset,
          ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
            ((-1 : ℤˣ) ^ koszulExponent par r.1 r.2) •
              (((x.coeff q.1).coeff r.1) * ((y.coeff q.2).coeff r.2))
      else 0 := by
  classical
  have hcoe_sum : ∀ (t : Finset (D × D)) (f : D × D →
      TauCeti.SuperMvPowerSeries par (AlgHom.id Q Q)),
      (∑ q ∈ t, f q).coeff m = ∑ q ∈ t, (f q).coeff m := by
    intro t f
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          SuperMvPowerSeries.coeff_add, ih]
  by_cases hm : OddSquarefree par m
  · rw [dite_eq_left hm]
    let s := (NovikovSeries.finite_setOf_add_eq x y d).toFinset
    have hs_prop : ∀ q ∈ s, q.1 + q.2 = d := fun q hq =>
      ((Set.Finite.mem_toFinset _).mp hq).1
    have hs_mem : ∀ u v, u + v = d → x.coeff u ≠ 0 → y.coeff v ≠ 0 → (u, v) ∈ s :=
      fun u v huv hu hv => (Set.Finite.mem_toFinset _).mpr ⟨huv, hu, hv⟩
    rw [NovikovSeries.coeff_mul_eq_sum (s := s) hs_prop hs_mem]
    rw [hcoe_sum s (fun q => x.coeff q.1 * y.coeff q.2)]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [SuperMvPowerSeries.coeff_mul _ _ hm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [show (AlgHom.id Q Q) ^ oddDegree par r.1 = AlgHom.id Q Q from one_pow _,
      AlgHom.id_apply]
  · rw [dite_eq_right hm, SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm]

/-- The coefficient of the Euler derivation at a Novikov class `d`: each bulk monomial
coefficient is scaled by `e d + |m|`. -/
def rpowEulerDerivCoeff {Γ : Type} [LinearOrder Γ] {D : Type} [AddCommMonoid D]
    (par : Γ → ZMod 2) (e : D →+ ℝ)
    (x : TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries par
      (AlgHom.id ℙ ℙ)) _ e) (d : D) :
    TauCeti.SuperMvPowerSeries par (AlgHom.id ℙ ℙ) :=
  { coeff := fun m =>
      (PowerSeries.C (HahnSeries.C ((e d : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ))
        * (x.coeff d).coeff m
    coeff_eq_zero_of_not_oddSquarefree := fun {m} hm => by
      rw [(x.coeff d).coeff_eq_zero_of_not_oddSquarefree hm, mul_zero] }

/-- If the Novikov-`d` coefficient of `x` vanishes, so does the `d`-coefficient of its Euler
derivation. -/
theorem rpowEulerDerivCoeff_eq_zero {Γ : Type} [LinearOrder Γ] {D : Type} [AddCommMonoid D]
    (par : Γ → ZMod 2) (e : D →+ ℝ)
    (x : TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries par
      (AlgHom.id ℙ ℙ)) _ e) {d : D} (h : x.coeff d = 0) :
    rpowEulerDerivCoeff par e x d = 0 := by
  apply TauCeti.SuperMvPowerSeries.ext
  funext m
  show (PowerSeries.C (HahnSeries.C ((e d : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ))
      * (x.coeff d).coeff m =
        (0 : TauCeti.SuperMvPowerSeries par (AlgHom.id ℙ ℙ)).coeff m
  rw [h, SuperMvPowerSeries.coeff_zero, mul_zero]

/-- The Euler derivation on the completed signed bulk ring over `PowerSeries (LaurentSeries ℂ)`:
the derivation witnessing the Euler equation of the quantum connection. The coefficient at class
`d` and bulk monomial `m` of an element `x` is scaled by `e d + |m|`, embedded as the sum of the
constant series `PowerSeries.C (HahnSeries.C (e d))` and the natural-number cast of the degree
`Finsupp.degree m`. -/
def rpowEulerDeriv {Γ : Type} [LinearOrder Γ] {D : Type} [AddCommMonoid D]
    (par : Γ → ZMod 2) (e : D →+ ℝ)
    (x : TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries par
      (AlgHom.id ℙ ℙ)) _ e) :
    TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries par (AlgHom.id ℙ ℙ)) _ e :=
  ⟨fun d => rpowEulerDerivCoeff par e x d,
    fun t => (x.finite_lt t).subset fun _d hd =>
      ⟨fun hz => hd.1 (rpowEulerDerivCoeff_eq_zero par e x hz), hd.2⟩⟩

/-- The origin power map: the Novikov-degree-`0` part of an element, viewed as a series of
constants. -/
def rpowOriginPow {Γ : Type} [LinearOrder Γ] {D : Type} [AddCommMonoid D]
    (par : Γ → ZMod 2) (e : D →+ ℝ)
    (a : TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries par
      (AlgHom.id ℙ ℙ)) _ e) :
    TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries par (AlgHom.id ℙ ℙ)) _ e :=
  TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C par (AlgHom.id ℙ ℙ) ((a.coeff 0).coeff 0))

/-- The Euler derivation is a derivation killing the origin terms, and acts
coefficientwise by scaling by `(e d : ℂ) + Finsupp.degree m`. -/
theorem rpow_euler_derivation
    {Γ : Type} [LinearOrder Γ] {D : Type} [AddCommMonoid D]
    (par : Γ → ZMod 2) (e : D →+ ℝ) :
    let R := TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries par
      (AlgHom.id ℙ ℙ)) _ e
    (∀ a b : R, rpowEulerDeriv par e (a + b) =
      rpowEulerDeriv par e a + rpowEulerDeriv par e b) ∧
    rpowEulerDeriv par e 0 = 0 ∧
    rpowEulerDeriv par e 1 = 0 ∧
    (∀ x y : R, rpowEulerDeriv par e (x * y) =
      x * rpowEulerDeriv par e y + rpowEulerDeriv par e x * y) ∧
    (∀ a : R, rpowEulerDeriv par e (rpowOriginPow par e a) = 0) ∧
    (∀ (x : R) (d : D) (m : Γ →₀ ℕ) (k : ℤ) (n : ℕ),
      (PowerSeries.coeff n (((rpowEulerDeriv par e x).coeff d).coeff m)).coeff k =
        ((e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)) *
          (PowerSeries.coeff n ((x.coeff d).coeff m)).coeff k) := by
  intro R
  set δ := rpowEulerDeriv par e with hδ_def
  have hσn : ∀ (n : ℕ) (z : ℙ), ((AlgHom.id ℙ ℙ) ^ n) z = z := by
    intro n
    induction n with
    | zero => intro z; rw [pow_zero]; rfl
    | succ n ih => intro z; rw [pow_succ, AlgHom.mul_apply, AlgHom.id_apply, ih]
  have hhahn_nat_smul : ∀ (n : ℕ) (k : ℤ) (h : LaurentSeries ℂ),
      (n • h).coeff k = n • h.coeff k :=
    fun n k h => congrFun HahnSeries.coeff_nsmul k
  have hzeroR : ∀ (d : D), (0 : R).coeff d = 0 := fun _ => TauCeti.NovikovSeries.coeff_zero _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    show (PowerSeries.C (HahnSeries.C ((e d : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ))
        * ((a + b).coeff d).coeff m = ((δ a + δ b).coeff d).coeff m
    rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add]
    change (PowerSeries.C (HahnSeries.C ((e d : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ))
        * ((a.coeff d).coeff m + (b.coeff d).coeff m) =
      (PowerSeries.C (HahnSeries.C ((e d : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ)) * (a.coeff d).coeff m +
      (PowerSeries.C (HahnSeries.C ((e d : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ)) * (b.coeff d).coeff m
    ring
  · apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    show (PowerSeries.C (HahnSeries.C ((e d : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ))
        * ((0 : R).coeff d).coeff m = ((0 : R).coeff d).coeff m
    rw [hzeroR d, SuperMvPowerSeries.coeff_zero, mul_zero]
  · classical
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    by_cases hd : d = 0
    · subst hd
      by_cases hm : m = 0
      · subst hm
        have hscale : PowerSeries.C (HahnSeries.C ((e 0 : ℂ))) + ((Finsupp.degree (0 : Γ →₀ ℕ) : ℕ) : ℙ) = 0 := by
          simp [map_zero]
        show (PowerSeries.C (HahnSeries.C ((e 0 : ℂ))) + ((Finsupp.degree (0 : Γ →₀ ℕ) : ℕ) : ℙ))
            * ((1 : R).coeff 0).coeff 0 = ((0 : R).coeff 0).coeff 0
        rw [hscale, zero_mul, hzeroR 0]
        rfl
      · have h2 : ((1 : R).coeff 0).coeff m = 0 := by
          have h1 : (1 : R).coeff 0 = 1 := (NovikovSeries.coeff_one _).trans (ite_eq_left rfl)
          rw [h1, SuperMvPowerSeries.coeff_one, ite_eq_right hm]
        show (PowerSeries.C (HahnSeries.C ((e 0 : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ))
            * ((1 : R).coeff 0).coeff m = ((0 : R).coeff 0).coeff m
        rw [h2, mul_zero, hzeroR 0]
        rfl
    · have h2 : (1 : R).coeff d = 0 := (NovikovSeries.coeff_one _).trans (ite_eq_right hd)
      show (PowerSeries.C (HahnSeries.C ((e d : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ))
          * ((1 : R).coeff d).coeff m = ((0 : R).coeff d).coeff m
      rw [h2, SuperMvPowerSeries.coeff_zero, mul_zero, hzeroR d]
      rfl
  · intro x y
    have hφ : ∀ (d₁ d₂ : D) (m₁ m₂ : Γ →₀ ℕ),
        PowerSeries.C (HahnSeries.C ((e (d₁ + d₂) : ℂ))) + ((Finsupp.degree (m₁ + m₂) : ℕ) : ℙ) =
          (PowerSeries.C (HahnSeries.C ((e d₁ : ℂ))) + ((Finsupp.degree m₁ : ℕ) : ℙ)) +
            (PowerSeries.C (HahnSeries.C ((e d₂ : ℂ))) + ((Finsupp.degree m₂ : ℕ) : ℙ)) := by
      intro d₁ d₂ m₁ m₂
      rw [map_add, map_add]
      push_cast
      rw [map_add, map_add]
      abel
    have hprod : ∀ (u v : R) (d : D) (s : Finset (D × D))
        (hs_prop : ∀ q ∈ s, q.1 + q.2 = d)
        (hs_mem : ∀ u' v', u' + v' = d → u.coeff u' ≠ 0 → v.coeff v' ≠ 0 → (u', v') ∈ s)
        (m : Γ →₀ ℕ), OddSquarefree par m →
        ((u * v).coeff d).coeff m =
          ∑ q ∈ s, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
            ((-1 : ℤˣ) ^ koszulExponent par r.1 r.2) •
              (((u.coeff q.1).coeff r.1) * ((v.coeff q.2).coeff r.2)) := by
      intro u v d s hs_prop hs_mem m hm
      have hcoe_sum : ∀ (t : Finset (D × D)) (f : D × D →
          TauCeti.SuperMvPowerSeries par (AlgHom.id ℙ ℙ)),
          (∑ q ∈ t, f q).coeff m = ∑ q ∈ t, (f q).coeff m := by
        intro t f
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha,
              SuperMvPowerSeries.coeff_add, ih]
      rw [NovikovSeries.coeff_mul_eq_sum (s := s) hs_prop hs_mem]
      rw [hcoe_sum s (fun q => u.coeff q.1 * v.coeff q.2)]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [SuperMvPowerSeries.coeff_mul _ _ hm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hσn]
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    by_cases hm : OddSquarefree par m
    · classical
      let s := (NovikovSeries.finite_setOf_add_eq x y d).toFinset
      have hs_prop : ∀ q ∈ s, q.1 + q.2 = d := fun q hq =>
        ((Set.Finite.mem_toFinset _).mp hq).1
      have hs_memXY : ∀ u' v', u' + v' = d → x.coeff u' ≠ 0 → y.coeff v' ≠ 0 → (u', v') ∈ s :=
        fun u' v' huv hu hv => (Set.Finite.mem_toFinset _).mpr ⟨huv, hu, hv⟩
      have hs_memWX : ∀ u' v', u' + v' = d → (δ x).coeff u' ≠ 0 → y.coeff v' ≠ 0 → (u', v') ∈ s := by
        intro u' v' huv hu hv
        refine hs_memXY u' v' huv ?_ hv
        intro h0
        apply hu
        apply SuperMvPowerSeries.ext
        funext m'
        show (PowerSeries.C (HahnSeries.C ((e u' : ℂ))) + ((Finsupp.degree m' : ℕ) : ℙ))
          * (x.coeff u').coeff m' = 0
        rw [h0, SuperMvPowerSeries.coeff_zero, mul_zero]
      have hs_memXW : ∀ u' v', u' + v' = d → x.coeff u' ≠ 0 → (δ y).coeff v' ≠ 0 → (u', v') ∈ s := by
        intro u' v' huv hu hv
        refine hs_memXY u' v' huv hu ?_
        intro h0
        apply hv
        apply SuperMvPowerSeries.ext
        funext m'
        show (PowerSeries.C (HahnSeries.C ((e v' : ℂ))) + ((Finsupp.degree m' : ℕ) : ℙ))
          * (y.coeff v').coeff m' = 0
        rw [h0, SuperMvPowerSeries.coeff_zero, mul_zero]
      have hsplit : ((x * δ y + δ x * y).coeff d).coeff m
          = ((x * δ y).coeff d).coeff m + ((δ x * y).coeff d).coeff m := by
        rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add]
      show ((δ (x * y)).coeff d).coeff m = ((x * δ y + δ x * y).coeff d).coeff m
      rw [hsplit]
      show (PowerSeries.C (HahnSeries.C ((e d : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ))
          * ((x * y).coeff d).coeff m =
        ((x * δ y).coeff d).coeff m + ((δ x * y).coeff d).coeff m
      have hWx : ((x * δ y).coeff d).coeff m =
          ∑ q ∈ s, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
            ((-1 : ℤˣ) ^ koszulExponent par r.1 r.2) •
              (((x.coeff q.1).coeff r.1) * ((δ y).coeff q.2).coeff r.2) :=
        hprod x (δ y) d s hs_prop hs_memXW m hm
      have hWy : ((δ x * y).coeff d).coeff m =
          ∑ q ∈ s, ∑ r ∈ Finset.HasAntidiagonal.antidiagonal m,
            ((-1 : ℤˣ) ^ koszulExponent par r.1 r.2) •
              (((δ x).coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2) :=
        hprod (δ x) y d s hs_prop hs_memWX m hm
      rw [hWx, hWy, hprod x y d s hs_prop hs_memXY m hm]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hqd : q.1 + q.2 = d := hs_prop q hq
      have hrm : r.1 + r.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hr
      have hφ' : PowerSeries.C (HahnSeries.C ((e d : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ) =
          (PowerSeries.C (HahnSeries.C ((e q.1 : ℂ))) + ((Finsupp.degree r.1 : ℕ) : ℙ)) +
            (PowerSeries.C (HahnSeries.C ((e q.2 : ℂ))) + ((Finsupp.degree r.2 : ℕ) : ℙ)) := by
        rw [← hqd, ← hrm]
        exact hφ q.1 q.2 r.1 r.2
      set u := (-1 : ℤˣ) ^ koszulExponent par r.1 r.2
      set X := (x.coeff q.1).coeff r.1
      set Y := (y.coeff q.2).coeff r.2
      set c := PowerSeries.C (HahnSeries.C ((e d : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ)
      set c1 := PowerSeries.C (HahnSeries.C ((e q.1 : ℂ))) + ((Finsupp.degree r.1 : ℕ) : ℙ)
      set c2 := PowerSeries.C (HahnSeries.C ((e q.2 : ℂ))) + ((Finsupp.degree r.2 : ℕ) : ℙ)
      show c * (u • (X * Y)) = u • (X * (c2 * Y)) + u • ((c1 * X) * Y)
      have hcw : c = c1 + c2 := hφ'
      rw [hcw, add_mul, mul_smul_comm, mul_smul_comm]
      have h1 : X * (c2 * Y) = c2 * (X * Y) := by rw [mul_left_comm X c2 Y]
      have h2 : (c1 * X) * Y = c1 * (X * Y) := mul_assoc c1 X Y
      rw [h1, h2]
      exact add_comm _ _
    · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm, NovikovSeries.coeff_add,
        SuperMvPowerSeries.coeff_add, SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm,
        SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm, add_zero]
  · classical
    intro a
    apply TauCeti.NovikovSeries.ext
    intro d
    by_cases hd : d = 0
    · subst hd
      apply TauCeti.SuperMvPowerSeries.ext
      funext m
      by_cases hm : m = 0
      · subst hm
        have h0 : PowerSeries.C (HahnSeries.C ((e 0 : ℂ))) + ((Finsupp.degree (0 : Γ →₀ ℕ) : ℕ) : ℙ) = 0 := by
          simp [map_zero]
        have horigin : (rpowOriginPow par e a).coeff 0 =
            TauCeti.SuperMvPowerSeries.C par (AlgHom.id ℙ ℙ) ((a.coeff 0).coeff 0) := by
          show (TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C par
            (AlgHom.id ℙ ℙ) ((a.coeff 0).coeff 0))).coeff 0 = _
          rw [TauCeti.NovikovSeries.coeff_single]
          exact Pi.single_eq_same 0 _
        show (PowerSeries.C (HahnSeries.C ((e 0 : ℂ))) + ((Finsupp.degree (0 : Γ →₀ ℕ) : ℕ) : ℙ))
            * ((rpowOriginPow par e a).coeff 0).coeff 0 = ((0 : R).coeff 0).coeff 0
        rw [h0, zero_mul, hzeroR 0]
        rfl
      · have hm0 : ((rpowOriginPow par e a).coeff 0).coeff m = 0 := by
          have horigin : (rpowOriginPow par e a).coeff 0 =
              TauCeti.SuperMvPowerSeries.C par (AlgHom.id ℙ ℙ) ((a.coeff 0).coeff 0) := by
            show (TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C par
              (AlgHom.id ℙ ℙ) ((a.coeff 0).coeff 0))).coeff 0 = _
            rw [TauCeti.NovikovSeries.coeff_single]
            exact Pi.single_eq_same 0 _
          rw [horigin, SuperMvPowerSeries.C_apply]
          exact SuperMvPowerSeries.coeff_monomial_ne hm _
        show (PowerSeries.C (HahnSeries.C ((e 0 : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ))
            * ((rpowOriginPow par e a).coeff 0).coeff m = ((0 : R).coeff 0).coeff m
        rw [hm0, mul_zero, hzeroR 0]
        rfl
    · apply TauCeti.SuperMvPowerSeries.ext
      funext m
      have hd0 : (rpowOriginPow par e a).coeff d = 0 := by
        show (TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C par
          (AlgHom.id ℙ ℙ) ((a.coeff 0).coeff 0))).coeff d = 0
        rw [TauCeti.NovikovSeries.coeff_single]
        exact Pi.single_eq_of_ne hd _
      show (PowerSeries.C (HahnSeries.C ((e d : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ))
          * ((rpowOriginPow par e a).coeff d).coeff m = ((0 : R).coeff d).coeff m
      rw [hd0, SuperMvPowerSeries.coeff_zero, mul_zero, hzeroR d]
      rfl
  · intro x d m k n
    show ((PowerSeries.coeff n
        ((PowerSeries.C (HahnSeries.C ((e d : ℂ))) + ((Finsupp.degree m : ℕ) : ℙ)) *
          (x.coeff d).coeff m)).coeff k =
      ((e d : ℂ) + ((Finsupp.degree m : ℕ) : ℂ)) *
        (PowerSeries.coeff n ((x.coeff d).coeff m)).coeff k)
    rw [add_mul, map_add, HahnSeries.coeff_add]
    have hC : (PowerSeries.coeff n
        ((PowerSeries.C (HahnSeries.C ((e d : ℂ)))) * (x.coeff d).coeff m)).coeff k =
        (e d : ℂ) * (PowerSeries.coeff n ((x.coeff d).coeff m)).coeff k := by
      rw [PowerSeries.coeff_C_mul]
      change ((HahnSeries.C ((e d : ℂ))) * PowerSeries.coeff n ((x.coeff d).coeff m)).coeff k = _
      rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
    have hD : (PowerSeries.coeff n
        (((Finsupp.degree m : ℕ) : ℙ) * (x.coeff d).coeff m)).coeff k =
        ((Finsupp.degree m : ℕ) : ℂ) *
          (PowerSeries.coeff n ((x.coeff d).coeff m)).coeff k := by
      rw [← nsmul_eq_mul (Finsupp.degree m) ((x.coeff d).coeff m), map_nsmul,
        hhahn_nat_smul, nsmul_eq_mul]
    rw [hC, hD, add_mul]

end HodgeAtoms
