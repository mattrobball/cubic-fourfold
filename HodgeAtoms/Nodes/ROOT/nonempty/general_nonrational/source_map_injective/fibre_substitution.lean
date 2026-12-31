module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.fibre_substitution_public.substCoeff

@[expose] public section

open Finset TauCeti

namespace HodgeAtoms.SourceMapInjective

/-- The binomial theorem divided by a factorial: the coefficients of the exponential of a sum
are the convolution of the coefficients of the two exponentials. -/
theorem add_pow_div_factorial {K : Type*} [Field K] [CharZero K] (a b : K) (n : ℕ) :
    (a + b) ^ n / (n.factorial : K) =
      ∑ p ∈ antidiagonal n,
        (a ^ p.1 / (p.1.factorial : K)) * (b ^ p.2 / (p.2.factorial : K)) := by
  rw [(Commute.all a b).add_pow' n, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain rfl : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
  have h1 : (p.1.factorial : K) ≠ 0 := by exact_mod_cast p.1.factorial_ne_zero
  have h2 : (p.2.factorial : K) ≠ 0 := by exact_mod_cast p.2.factorial_ne_zero
  have h3 : ((p.1 + p.2).factorial : K) ≠ 0 := by
    exact_mod_cast (p.1 + p.2).factorial_ne_zero
  rw [nsmul_eq_mul, Nat.cast_add_choose K]
  field_simp

/-- The multi-index form of `add_pow_div_factorial`. -/
theorem prod_add_pow_div {m : ℕ} (a b : Fin m → ℂ) (v : Fin m →₀ ℕ) :
    ∏ i, (a i + b i) ^ v i / ((v i).factorial : ℂ) =
      ∑ p ∈ antidiagonal v, (∏ i, a i ^ p.1 i / ((p.1 i).factorial : ℂ)) *
        ∏ i, b i ^ p.2 i / ((p.2 i).factorial : ℂ) := by
  simp_rw [add_pow_div_factorial]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_bij'
    (fun x _ => (Finsupp.equivFunOnFinite.symm fun i => (x i).1,
      Finsupp.equivFunOnFinite.symm fun i => (x i).2))
    (fun p _ i => (p.1 i, p.2 i)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [HasAntidiagonal.mem_antidiagonal]
    ext i
    exact HasAntidiagonal.mem_antidiagonal.mp (Fintype.mem_piFinset.mp hx i)
  · intro p hp
    refine Fintype.mem_piFinset.mpr fun i => HasAntidiagonal.mem_antidiagonal.mpr ?_
    simpa using DFunLike.congr_fun (HasAntidiagonal.mem_antidiagonal.mp hp) i
  · intro x _
    rfl
  · intro p _
    exact Prod.ext (by ext i; rfl) (by ext i; rfl)
  · intro x _
    simp [Finset.prod_mul_distrib]

variable {H X : Type*} [AddCommMonoid H] [DecidableEq X] {m : ℕ}


/-- The exponential of a sum of classes is the product of the exponentials. -/
theorem expCoeff_add (ℓ : Fin m → H →+ ℂ) (v : Fin m →₀ ℕ) (β γ : H) :
    expCoeff ℓ v (β + γ) =
      ∑ p ∈ antidiagonal v, expCoeff ℓ p.1 β * expCoeff ℓ p.2 γ := by
  have hconv : ∀ (x : Fin m → ℂ) (w : Fin m →₀ ℕ),
      (∏ i, (x i) ^ (w i) * PowerSeries.coeff (w i) (PowerSeries.exp ℂ)) =
        ∏ i, (x i) ^ (w i) / (((w i).factorial : ℕ) : ℂ) := by
    intro x w
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [div_eq_mul_inv]
    have h1 : PowerSeries.coeff (w i) (PowerSeries.exp ℂ) =
        (((w i).factorial : ℕ) : ℂ)⁻¹ := by
      rw [PowerSeries.coeff_exp, one_div, map_inv₀]
      simp
    rw [h1]
  simp only [expCoeff, map_add]
  simp_rw [hconv]
  exact prod_add_pow_div _ _ v

/-- The exponential of the zero class is `1`. -/
theorem expCoeff_zero {R : Type*} [CommRing R] [Algebra ℚ R] (ℓ : Fin m → H →+ R)
    (v : Fin m →₀ ℕ) :
    expCoeff ℓ v (0 : H) = if v = 0 then 1 else 0 := by
  split_ifs with h
  · subst h
    simp [expCoeff]
  · obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp h
    refine Finset.prod_eq_zero (mem_univ i) ?_
    have hi' : v i ≠ 0 := by simpa using hi
    simp [hi']

local notation "splitIdx" => Finsupp.sumFinsuppAddEquivProdFinsupp

/-- An antidiagonal sum over multi-indices on `X ⊕ Y` is a double antidiagonal sum. -/
theorem sum_antidiagonal_split {Y : Type*} [DecidableEq Y] {A : Type*} [AddCommMonoid A]
    (n : X ⊕ Y →₀ ℕ) (F : ((X →₀ ℕ) × (Y →₀ ℕ)) → ((X →₀ ℕ) × (Y →₀ ℕ)) → A) :
    ∑ p ∈ antidiagonal n, F (splitIdx p.1) (splitIdx p.2) =
      ∑ pu ∈ antidiagonal (splitIdx n).1, ∑ pv ∈ antidiagonal (splitIdx n).2,
        F (pu.1, pv.1) (pu.2, pv.2) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun p _ => (((splitIdx p.1).1, (splitIdx p.2).1), ((splitIdx p.1).2, (splitIdx p.2).2)))
    (fun q _ => ((splitIdx).symm (q.1.1, q.2.1), (splitIdx).symm (q.1.2, q.2.2))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    have hp' := HasAntidiagonal.mem_antidiagonal.mp hp
    refine Finset.mem_product.mpr ⟨HasAntidiagonal.mem_antidiagonal.mpr ?_,
      HasAntidiagonal.mem_antidiagonal.mpr ?_⟩
    · rw [← hp', map_add]; rfl
    · rw [← hp', map_add]; rfl
  · intro q hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
    have h1' := HasAntidiagonal.mem_antidiagonal.mp h1
    have h2' := HasAntidiagonal.mem_antidiagonal.mp h2
    refine HasAntidiagonal.mem_antidiagonal.mpr ?_
    apply (splitIdx).injective
    rw [map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact Prod.ext h1' h2'
  · intro p _
    simp
  · intro q _
    simp
  · intro p _
    simp

variable {eH : H →+ ℝ}


omit [DecidableEq X] in
/-- A nonzero coefficient of `substCoeff` comes from a nonzero coefficient of the series. -/
theorem coeff_ne_zero_of_substCoeff {N : ℕ} {d : H →+ ℤ} {ℓ : Fin m → H →+ ℚ}
    {a : NovikovSeries (MvPowerSeries X ℂ) H eH} {u : X →₀ ℕ} {v : Fin m →₀ ℕ} {β : H}
    (h : (substCoeff N d ℓ a u v).coeff β ≠ 0) : MvPowerSeries.coeff u (a.coeff β) ≠ 0 := by
  intro h0
  apply h
  simp [substCoeff, h0]

/-- `substCoeff` turns the Novikov product into a double convolution in the bulk and divisor
exponents. -/
theorem coeff_substCoeff_mul (N : ℕ) (d : H →+ ℤ) (ℓ : Fin m → H →+ ℚ)
    (a b : NovikovSeries (MvPowerSeries X ℂ) H eH) (u : X →₀ ℕ) (v : Fin m →₀ ℕ) (β : H) :
    (substCoeff N d ℓ (a * b) u v).coeff β =
      ∑ pu ∈ antidiagonal u, ∑ pv ∈ antidiagonal v,
        (substCoeff N d ℓ a pu.1 pv.1 * substCoeff N d ℓ b pu.2 pv.2).coeff β := by
  classical
  set S := (NovikovSeries.finite_setOf_add_eq a b β).toFinset with hS
  have hmem : ∀ q ∈ S, q.1 + q.2 = β := fun q hq => ((Set.Finite.mem_toFinset _).mp hq).1
  have hterm : ∀ (pu : (X →₀ ℕ) × (X →₀ ℕ)) (pv : (Fin m →₀ ℕ) × (Fin m →₀ ℕ)),
      (substCoeff N d ℓ a pu.1 pv.1 * substCoeff N d ℓ b pu.2 pv.2).coeff β =
        ∑ q ∈ S, HahnSeries.single ((N : ℤ) * d β)
          ((MvPowerSeries.coeff pu.1 (a.coeff q.1) * MvPowerSeries.coeff pu.2 (b.coeff q.2)) *
            (expCoeff (fun i => (algebraMap ℚ ℂ).toAddMonoidHom.comp (ℓ i)) pv.1 q.1 *
              expCoeff (fun i => (algebraMap ℚ ℂ).toAddMonoidHom.comp (ℓ i)) pv.2 q.2)) := by
    intro pu pv
    rw [NovikovSeries.coeff_mul_eq_sum (s := S) hmem ?_]
    · refine Finset.sum_congr rfl fun q hq => ?_
      have hc : (N : ℤ) * d β = (N : ℤ) * d q.1 + (N : ℤ) * d q.2 := by
        rw [← hmem q hq, map_add, mul_add]
      change (HahnSeries.single _ _ * HahnSeries.single _ _ : LaurentSeries ℂ) = _
      rw [HahnSeries.single_mul_single, hc]
      congr 1
      ring
    · intro x y hxy hx hy
      refine (Set.Finite.mem_toFinset _).mpr ⟨hxy, ?_, ?_⟩
      · exact fun h0 => coeff_ne_zero_of_substCoeff hx (by simp [h0])
      · exact fun h0 => coeff_ne_zero_of_substCoeff hy (by simp [h0])
  simp_rw [hterm]
  have hL : (substCoeff N d ℓ (a * b) u v).coeff β =
      ∑ q ∈ S, HahnSeries.single ((N : ℤ) * d β)
        (MvPowerSeries.coeff u (a.coeff q.1 * b.coeff q.2) *
          expCoeff (fun i => (algebraMap ℚ ℂ).toAddMonoidHom.comp (ℓ i)) v β) := by
    change HahnSeries.single _
      (MvPowerSeries.coeff u ((a * b).coeff β) *
        expCoeff (fun i => (algebraMap ℚ ℂ).toAddMonoidHom.comp (ℓ i)) v β) = _
    rw [NovikovSeries.coeff_mul, map_sum, Finset.sum_mul]
    exact map_sum (HahnSeries.single.addMonoidHom ((N : ℤ) * d β)) _ _
  rw [hL]
  have hq : ∀ q ∈ S, (HahnSeries.single ((N : ℤ) * d β)
        (MvPowerSeries.coeff u (a.coeff q.1 * b.coeff q.2) *
          expCoeff (fun i => (algebraMap ℚ ℂ).toAddMonoidHom.comp (ℓ i)) v β) :
        LaurentSeries ℂ) =
      ∑ pu ∈ antidiagonal u, ∑ pv ∈ antidiagonal v, HahnSeries.single ((N : ℤ) * d β)
        ((MvPowerSeries.coeff pu.1 (a.coeff q.1) * MvPowerSeries.coeff pu.2 (b.coeff q.2)) *
          (expCoeff (fun i => (algebraMap ℚ ℂ).toAddMonoidHom.comp (ℓ i)) pv.1 q.1 *
            expCoeff (fun i => (algebraMap ℚ ℂ).toAddMonoidHom.comp (ℓ i)) pv.2 q.2)) := by
    intro q hq
    rw [MvPowerSeries.coeff_mul, ← hmem q hq, expCoeff_add, hmem q hq, Finset.sum_mul_sum]
    exact (map_sum (HahnSeries.single.addMonoidHom ((N : ℤ) * d β)) _ _).trans
      (Finset.sum_congr rfl fun pu _ =>
        map_sum (HahnSeries.single.addMonoidHom ((N : ℤ) * d β)) _ _)
  rw [Finset.sum_congr rfl hq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun pu _ => ?_
  rw [Finset.sum_comm]

/-- The substitution as a ring homomorphism into power series over the Novikov series on the same
monoid of classes. -/
noncomputable def substHom (N : ℕ) (d : H →+ ℤ) (ℓ : Fin m → H →+ ℚ) :
    NovikovSeries (MvPowerSeries X ℂ) H eH →+*
      MvPowerSeries (X ⊕ Fin m) (NovikovSeries (LaurentSeries ℂ) H eH) where
  toFun a := fun n => substCoeff N d ℓ a (splitIdx n).1 (splitIdx n).2
  map_one' := by
    classical
    refine MvPowerSeries.ext fun n => NovikovSeries.ext fun β => ?_
    rw [MvPowerSeries.coeff_one]
    change HahnSeries.single _ (MvPowerSeries.coeff _
      ((1 : NovikovSeries (MvPowerSeries X ℂ) H eH).coeff β) *
        expCoeff (fun i => (algebraMap ℚ ℂ).toAddMonoidHom.comp (ℓ i)) _ β) = _
    by_cases hβ : β = 0
    · subst hβ
      have hprod : MvPowerSeries.coeff (splitIdx n).1 (1 : MvPowerSeries X ℂ) *
          expCoeff (fun i => (algebraMap ℚ ℂ).toAddMonoidHom.comp (ℓ i))
            (splitIdx n).2 (0 : H) = if n = 0 then 1 else 0 := by
        rw [MvPowerSeries.coeff_one, expCoeff_zero]
        by_cases hn : n = 0
        · subst hn
          simp
        · have hne : ¬((splitIdx n).1 = 0 ∧ (splitIdx n).2 = 0) := fun h =>
            hn ((splitIdx).map_eq_zero_iff.mp (Prod.ext h.1 h.2))
          rw [ite_eq_right hn]
          by_cases h1 : (splitIdx n).1 = 0
          · have h2 : (splitIdx n).2 ≠ 0 := fun h2 => hne ⟨h1, h2⟩
            rw [ite_eq_right h2, mul_zero]
          · rw [ite_eq_right h1, zero_mul]
      rw [NovikovSeries.coeff_one, ite_eq_left rfl, hprod, map_zero, mul_zero]
      split_ifs <;> simp [NovikovSeries.coeff_one]
    · rw [NovikovSeries.coeff_one, ite_eq_right hβ, map_zero, zero_mul]
      split_ifs <;> simp [NovikovSeries.coeff_one, hβ]
  map_mul' a b := by
    classical
    refine MvPowerSeries.ext fun n => NovikovSeries.ext fun β => ?_
    let A : MvPowerSeries (X ⊕ Fin m) (NovikovSeries (LaurentSeries ℂ) H eH) :=
      fun n => substCoeff N d ℓ a (splitIdx n).1 (splitIdx n).2
    let B : MvPowerSeries (X ⊕ Fin m) (NovikovSeries (LaurentSeries ℂ) H eH) :=
      fun n => substCoeff N d ℓ b (splitIdx n).1 (splitIdx n).2
    change (substCoeff N d ℓ (a * b) (splitIdx n).1 (splitIdx n).2).coeff β =
      (MvPowerSeries.coeff n (A * B)).coeff β
    rw [MvPowerSeries.coeff_mul]
    change (substCoeff N d ℓ (a * b) (splitIdx n).1 (splitIdx n).2).coeff β =
      (∑ p ∈ antidiagonal n, substCoeff N d ℓ a (splitIdx p.1).1 (splitIdx p.1).2 *
        substCoeff N d ℓ b (splitIdx p.2).1 (splitIdx p.2).2).coeff β
    rw [sum_antidiagonal_split n
      (fun q r => substCoeff N d ℓ a q.1 q.2 * substCoeff N d ℓ b r.1 r.2),
      coeff_substCoeff_mul]
    simp only [NovikovSeries.coeff_sum]
  map_zero' := by
    refine MvPowerSeries.ext fun n => NovikovSeries.ext fun β => ?_
    change HahnSeries.single _ (MvPowerSeries.coeff _ (0 : MvPowerSeries X ℂ) * _) = 0
    simp
  map_add' a b := by
    refine MvPowerSeries.ext fun n => NovikovSeries.ext fun β => ?_
    change HahnSeries.single _ (MvPowerSeries.coeff _ (a.coeff β + b.coeff β) * _) =
      HahnSeries.single _ _ + HahnSeries.single _ _
    rw [map_add, add_mul]
    exact map_add (HahnSeries.single.addMonoidHom _) _ _

end HodgeAtoms.SourceMapInjective
