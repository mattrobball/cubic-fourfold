module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic

public section

namespace HodgeAtoms

open TauCeti Finset

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

set_option quotPrecheck false

section EulerWeightOp

variable {D K A : Type} [AddCommMonoid D] [LinearOrder K] [CommRing A]
variable (p : K → ZMod 2) (e : D →+ ℝ) (ι : ℂ →+* A) (w : (D × (K →₀ ℕ)) →+ ℂ)

/-- The energy weight of a class-monomial pair, as a complex number: `w (d, m) = e d`. -/
def eulerEnergyHom {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (e : D →+ ℝ) : (D × (K →₀ ℕ)) →+ ℂ where
  toFun t := ((e t.1 : ℝ) : ℂ)
  map_zero' := by rw [Prod.fst_zero, map_zero, Complex.ofReal_zero]
  map_add' x y := by simp [Prod.fst_add, map_add e, Complex.ofReal_add]

/-- The Euler weight of a class-monomial pair, as a complex number:
`w (d, m) = e d + Finsupp.degree m`. -/
def eulerWeightHom {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (e : D →+ ℝ) : (D × (K →₀ ℕ)) →+ ℂ where
  toFun t := ((e t.1 : ℝ) : ℂ) + ((Finsupp.degree t.2 : ℕ) : ℂ)
  map_zero' := by rw [Prod.fst_zero, Prod.snd_zero, map_zero, map_zero Finsupp.degree,
    Complex.ofReal_zero, Nat.cast_zero, add_zero]
  map_add' x y := by
    rw [Prod.fst_add, Prod.snd_add, map_add e, map_add Finsupp.degree,
      Complex.ofReal_add, Nat.cast_add]
    ring

/-- The diagonal operator on loop series multiplying the coefficient at class `d` and monomial
`m` by the complex number `w (d, m)`, read through `ι : ℂ →+* A`. The weight is additive on the
class-monomial monoid, so the operator satisfies the Leibniz rule. -/
def eulerWeightOp : 𝒮(p,e,A) →+ 𝒮(p,e,A) where
  toFun x :=
    { coeff := fun d =>
        { coeff := fun m => ι (w (d, m)) * (x.coeff d).coeff m
          coeff_eq_zero_of_not_oddSquarefree := fun {m} hm => by
            rw [(x.coeff d).coeff_eq_zero_of_not_oddSquarefree hm, mul_zero] }
      finite_lt := fun C =>
        (x.finite_lt C).subset fun d hd =>
          ⟨fun hEq => hd.1 (TauCeti.SuperMvPowerSeries.ext (funext fun m => by
              show ι (w (d, m)) * (x.coeff d).coeff m =
                (0 : SuperMvPowerSeries p (AlgHom.id A A)).coeff m
              rw [hEq, TauCeti.SuperMvPowerSeries.coeff_zero, mul_zero])), hd.2⟩ }
  map_zero' := by
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    show ι (w (d, m)) * ((0 : 𝒮(p,e,A)).coeff d).coeff m =
      ((0 : 𝒮(p,e,A)).coeff d).coeff m
    simp [TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero]
  map_add' x y := by
    apply TauCeti.NovikovSeries.ext
    intro d
    apply TauCeti.SuperMvPowerSeries.ext
    funext m
    show ι (w (d, m)) * ((x + y).coeff d).coeff m =
      (ι (w (d, m)) * (x.coeff d).coeff m) + ι (w (d, m)) * (y.coeff d).coeff m
    rw [TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add, mul_add]

/-- The coefficients of `eulerWeightOp`. -/
theorem eulerWeightOp_coeff (x : 𝒮(p,e,A)) (d : D) (m : K →₀ ℕ) :
    ((eulerWeightOp p e ι w x).coeff d).coeff m = ι (w (d, m)) * (x.coeff d).coeff m :=
  by rfl

/-- The diagonal operator is a derivation: `E (x * y) = E x * y + x * E y`. Expand a
class-monomial convolution pair `(q.1, r.1)` and `(q.2, r.2)`; the weight is additive on the
class-monomial monoid, so its value on the total pair `(q.1 + q.2, r.1 + r.2)` splits as the sum
of the two values, and the `ℂ`-valued ring homomorphism `ι` turns the split into a sum of `A`. -/
theorem eulerWeightOp_mul (x y : 𝒮(p,e,A)) :
    eulerWeightOp p e ι w (x * y) =
      eulerWeightOp p e ι w x * y + x * eulerWeightOp p e ι w y := by
  classical
  apply TauCeti.NovikovSeries.ext
  intro d
  apply TauCeti.SuperMvPowerSeries.ext
  funext m
  by_cases hm : TauCeti.OddSquarefree p m
  · set s := (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset with hs
    have hs_prop : ∀ q ∈ s, q.1 + q.2 = d := fun q hq => ((Set.Finite.mem_toFinset _).1 hq).1
    have hs_mem : ∀ u v, u + v = d → x.coeff u ≠ 0 → y.coeff v ≠ 0 → (u, v) ∈ s :=
      fun u v huv hu hv => (Set.Finite.mem_toFinset _).2 ⟨huv, hu, hv⟩
    have hopx : ∀ {u}, x.coeff u = 0 → (eulerWeightOp p e ι w x).coeff u = 0 := by
      intro u hEq
      apply TauCeti.SuperMvPowerSeries.ext
      funext m
      rw [eulerWeightOp_coeff p e ι w x u m, hEq, TauCeti.SuperMvPowerSeries.coeff_zero,
        mul_zero]
    have hopy : ∀ {v}, y.coeff v = 0 → (eulerWeightOp p e ι w y).coeff v = 0 := by
      intro v hEq
      apply TauCeti.SuperMvPowerSeries.ext
      funext m
      rw [eulerWeightOp_coeff p e ι w y v m, hEq, TauCeti.SuperMvPowerSeries.coeff_zero,
        mul_zero]
    have hs_mem1 : ∀ u v, u + v = d → (eulerWeightOp p e ι w x).coeff u ≠ 0 →
        y.coeff v ≠ 0 → (u, v) ∈ s := by
      intro u v huv hu hv
      exact (Set.Finite.mem_toFinset _).2 ⟨huv, fun hEq => hu (hopx hEq), hv⟩
    have hs_mem2 : ∀ u v, u + v = d → x.coeff u ≠ 0 →
        (eulerWeightOp p e ι w y).coeff v ≠ 0 → (u, v) ∈ s := by
      intro u v huv hu hv
      exact (Set.Finite.mem_toFinset _).2 ⟨huv, hu, fun hEq => hv (hopy hEq)⟩
    -- the convolution of the two factors at a pair `q`
    have hconv : ∀ q ∈ s,
        (x.coeff q.1 * y.coeff q.2).coeff m
          = ∑ r ∈ antidiagonal m, ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) •
              ((x.coeff q.1).coeff r.1 * (y.coeff q.2).coeff r.2) := by
      intro q _
      rw [superCoeff_mul _ _ hm]
    -- the convolution of `op x` with `y`
    have hconv1 : ∀ q ∈ s,
        ((eulerWeightOp p e ι w x).coeff q.1 * y.coeff q.2).coeff m
          = ∑ r ∈ antidiagonal m, ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) •
              ((ι (w (q.1, r.1)) * (x.coeff q.1).coeff r.1) * (y.coeff q.2).coeff r.2) := by
      intro q _
      rw [superCoeff_mul _ _ hm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [eulerWeightOp_coeff]
    -- the convolution of `x` with `op y`
    have hconv2 : ∀ q ∈ s,
        (x.coeff q.1 * (eulerWeightOp p e ι w y).coeff q.2).coeff m
          = ∑ r ∈ antidiagonal m, ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) •
              ((x.coeff q.1).coeff r.1 * (ι (w (q.2, r.2)) * (y.coeff q.2).coeff r.2)) := by
      intro q _
      rw [superCoeff_mul _ _ hm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [eulerWeightOp_coeff]
    -- expand both sides into double sums over `(q, r)`
    rw [eulerWeightOp_coeff, TauCeti.NovikovSeries.coeff_add,
      TauCeti.SuperMvPowerSeries.coeff_add,
      TauCeti.NovikovSeries.coeff_mul_eq_sum (s := s) hs_prop hs_mem,
      TauCeti.NovikovSeries.coeff_mul_eq_sum (s := s) hs_prop hs_mem1,
      TauCeti.NovikovSeries.coeff_mul_eq_sum (s := s) hs_prop hs_mem2,
      superCoeff_sum s _ m, superCoeff_sum s _ m, superCoeff_sum s _ m,
      Finset.sum_congr rfl hconv, Finset.sum_congr rfl hconv1, Finset.sum_congr rfl hconv2,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqd : q.1 + q.2 = d := hs_prop q hq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r.1 + r.2 = m := mem_antidiagonal.mp hr
    have hpair : ((q.1), r.1) + ((q.2), r.2) = (d, m) := by
      rw [← hqd, ← hrm]
      rfl
    have hwd : w (d, m) = w ((q.1), r.1) + w ((q.2), r.2) := by
      rw [← hpair, map_add]
    rw [hwd, map_add]
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p r.1 r.2) with h | h
    · rw [h]; simp only [one_smul]; ring
    · rw [h]; simp only [Units.neg_smul, one_smul]; ring
  · rw [eulerWeightOp_coeff, TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm,
      mul_zero, TauCeti.NovikovSeries.coeff_add, TauCeti.SuperMvPowerSeries.coeff_add,
      TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm,
      TauCeti.SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm, add_zero]

end EulerWeightOp

end HodgeAtoms
