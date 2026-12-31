module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_formal_gaussian_stationary_transform
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_pole_laurent_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_discrete_modes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_discrete_mode_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_shifted_kirwan_germ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_normalized_laurent_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_laurent_value
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import TauCeti.RingTheory.Polynomial.Pochhammer
public import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.GroupTheory.Complement
import Mathlib.Order.SuccPred.Fin
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.PicardGroup
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Homotopy.Contractible
import TauCeti.Topology.Algebra.ProperAction.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

public section

namespace HodgeAtoms

/-- The translated rational germ is regular at the normal-root origin and its
value gives the coefficient of the finite-product discrete transform. -/
@[blueprint "fixed_divisor_shifted_germ_coefficients"]
theorem fixedDivisorShiftedGermCoefficients {R : Type*} [CommRing R] [Algebra ℚ R]
    (z : Rˣ) (p : Polynomial R) (a : ℕ+ →₀ R) (n : ℤ) :
    let g := fixedDivisorShiftedKirwanGerm z p a n
    (∀ j : ℤ, j < 0 → g.coeff j = 0) ∧
      g.coeff 0 = (fixedDivisorDiscreteModes z p a).coeff n := by
  classical
  obtain ⟨Reg, hReg⟩ : ∃ Reg : LaurentSeries R → R → Prop, ∀ x c, Reg x c ↔
      ∃ P : PowerSeries R, x = HahnSeries.ofPowerSeries ℤ R P ∧
        PowerSeries.constantCoeff P = c := ⟨_, fun _ _ => Iff.rfl⟩
  have reg_mul : ∀ {x y : LaurentSeries R} {c d : R}, Reg x c → Reg y d →
      Reg (x * y) (c * d) := by
    intro x y c d hx hy
    obtain ⟨P, rfl, rfl⟩ := (hReg _ _).1 hx
    obtain ⟨Q, rfl, rfl⟩ := (hReg _ _).1 hy
    exact (hReg _ _).2 ⟨P * Q, (map_mul _ P Q).symm, map_mul _ P Q⟩
  have reg_add : ∀ {x y : LaurentSeries R} {c d : R}, Reg x c → Reg y d →
      Reg (x + y) (c + d) := by
    intro x y c d hx hy
    obtain ⟨P, rfl, rfl⟩ := (hReg _ _).1 hx
    obtain ⟨Q, rfl, rfl⟩ := (hReg _ _).1 hy
    exact (hReg _ _).2 ⟨P + Q, (map_add _ P Q).symm, map_add _ P Q⟩
  have reg_C : ∀ b : R, Reg (HahnSeries.C b) b := fun b =>
    (hReg _ _).2 ⟨PowerSeries.C b, (HahnSeries.ofPowerSeries_C b).symm, by simp⟩
  have reg_one : Reg 1 1 := by simpa using reg_C 1
  have reg_zero : Reg 0 0 := by simpa using reg_C 0
  have reg_eval : ∀ {x : LaurentSeries R} {c : R}, Reg x c →
      Reg (p.eval₂ HahnSeries.C x) (p.eval c) := by
    intro x c hx
    obtain ⟨P, rfl, rfl⟩ := (hReg _ _).1 hx
    refine (hReg _ _).2 ⟨p.eval₂ PowerSeries.C P, ?_, ?_⟩
    · rw [Polynomial.hom_eval₂]
      congr 1
      ext b
      simp [HahnSeries.ofPowerSeries_C]
    · rw [Polynomial.hom_eval₂]
      have : (PowerSeries.constantCoeff (R := R)).comp PowerSeries.C = RingHom.id R := by
        ext b
        simp
      rw [this]
      rfl
  have reg_prod : ∀ (s : Finset ℤ) (f : ℤ → LaurentSeries R) (c : ℤ → R),
      (∀ i ∈ s, Reg (f i) (c i)) → Reg (∏ i ∈ s, f i) (∏ i ∈ s, c i) := by
    intro s f c
    induction s using Finset.induction_on with
    | empty => intro _; simpa using reg_one
    | insert i s hi ih =>
      intro h
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      exact reg_mul (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
  have reg_sum : ∀ (s : Finset ℕ+) (f : ℕ+ → LaurentSeries R) (c : ℕ+ → R),
      (∀ i ∈ s, Reg (f i) (c i)) → Reg (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
    intro s f c
    induction s using Finset.induction_on with
    | empty => intro _; simpa using reg_zero
    | insert i s hi ih =>
      intro h
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact reg_add (h i (Finset.mem_insert_self _ _))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
  have reg_coeff : ∀ {x : LaurentSeries R} {c : R}, Reg x c →
      (∀ j : ℤ, j < 0 → x.coeff j = 0) ∧ x.coeff 0 = c := by
    intro x c hx
    obtain ⟨P, rfl, rfl⟩ := (hReg _ _).1 hx
    constructor
    · intro j hj
      rw [HahnSeries.ofPowerSeries_apply]
      apply HahnSeries.embDomain_of_notMem_range
      rintro ⟨k, hk⟩
      change (k : ℤ) = j at hk
      omega
    · simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) P 0
  have prod_neg : ∀ l : ℕ, ∏ c ∈ Finset.Ioo (-((l : ℤ) + 1)) 0, (((c : ℤ) : R) * (z : R)) =
      (l.factorial : R) * (-(z : R)) ^ l := by
    intro l
    induction l with
    | zero =>
      have hs : Finset.Ioo (-(((0 : ℕ) : ℤ) + 1)) 0 = ∅ := by
        ext c
        simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]
        push_cast
        omega
      rw [hs]
      simp
    | succ l ih =>
      have hs : Finset.Ioo (-(((l + 1 : ℕ) : ℤ) + 1)) 0 =
          insert (-((l : ℤ) + 1)) (Finset.Ioo (-((l : ℤ) + 1)) 0) := by
        ext c
        simp only [Finset.mem_Ioo, Finset.mem_insert]
        push_cast
        omega
      rw [hs, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
      push_cast
      ring
  have prod_pos : ∀ l : ℕ, ∏ c ∈ Finset.Ioc (0 : ℤ) l,
      (algebraMap ℚ R ((c : ℤ) : ℚ)⁻¹ * (↑(z⁻¹) : R)) =
        (↑(z⁻¹) : R) ^ l * algebraMap ℚ R (l.factorial : ℚ)⁻¹ := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      have hs : Finset.Ioc (0 : ℤ) ((l + 1 : ℕ) : ℤ) =
          insert ((l : ℤ) + 1) (Finset.Ioc (0 : ℤ) l) := by
        ext c
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        push_cast
        omega
      rw [hs, Finset.prod_insert (by simp), ih, Nat.factorial_succ]
      have hl : ((l : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      rw [mul_inv, map_mul]
      ring
  have key : ∀ factor : ℤ → (LaurentSeries R)ˣ,
      (∀ j : ℤ, Reg (factor j : LaurentSeries R) ((j : R) * (z : R))) →
      (∀ j : ℤ, j ≠ 0 → Reg (↑(factor j)⁻¹ : LaurentSeries R)
        (algebraMap ℚ R (j : ℚ)⁻¹ * (↑(z⁻¹) : R))) →
      Reg ((iritaniChernMultiplier factor n : (LaurentSeries R)ˣ) *
        (p.eval₂ HahnSeries.C (factor n : LaurentSeries R) +
          a.sum (fun k b => HahnSeries.C b * (↑((factor (n + k.val))⁻¹) : LaurentSeries R))))
        ((fixedDivisorDiscreteModes z p a).coeff n) := by
    intro factor hf hinv
    rcases lt_or_ge n 0 with hn | hn
    · obtain ⟨l, rfl⟩ : ∃ l : ℕ, n = -((l : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
      let m : ℕ+ := ⟨l + 1, Nat.succ_pos l⟩
      have hmval : ((m : ℕ) : ℤ) = (l : ℤ) + 1 := by simp [m]
      have hM : ((iritaniChernMultiplier factor (-((l : ℤ) + 1)) : (LaurentSeries R)ˣ) :
          LaurentSeries R) = (factor 0 : LaurentSeries R) *
            ∏ c ∈ Finset.Ioo (-((l : ℤ) + 1)) 0, (factor c : LaurentSeries R) := by
        unfold iritaniChernMultiplier
        have hs : Finset.Ioc (-((l : ℤ) + 1)) 0 =
            insert 0 (Finset.Ioo (-((l : ℤ) + 1)) 0) := by
          ext c
          simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]
          omega
        rw [ite_eq_left hn, hs, Finset.prod_insert (by simp), Units.val_mul, Units.coe_prod]
      have hsum : Reg (∑ k ∈ a.support, (factor 0 : LaurentSeries R) *
          (HahnSeries.C (a k) *
            (↑((factor (-((l : ℤ) + 1) + k.val))⁻¹) : LaurentSeries R)))
          (∑ k ∈ a.support, if k = m then a k else 0) := by
        refine reg_sum _ _ _ fun k _ => ?_
        by_cases hk : k = m
        · subst hk
          have hj : -((l : ℤ) + 1) + ((m : ℕ) : ℤ) = 0 := by omega
          rw [hj, ite_eq_left rfl, mul_left_comm, Units.mul_inv, mul_one]
          exact reg_C _
        · have hj : -((l : ℤ) + 1) + ((k : ℕ) : ℤ) ≠ 0 := by
            intro h
            apply hk
            apply PNat.eq
            have : ((k : ℕ) : ℤ) = ((m : ℕ) : ℤ) := by omega
            exact_mod_cast this
          have h := reg_mul (hf 0) (reg_mul (reg_C (a k)) (hinv _ hj))
          rw [ite_eq_right hk]
          simpa using h
      have hsumval : (∑ k ∈ a.support, if k = m then a k else 0) = a m := by
        rw [Finset.sum_ite_eq']
        split_ifs with h
        · rfl
        · exact (Finsupp.notMem_support_iff.1 h).symm
      rw [hsumval] at hsum
      have hS := reg_add (reg_mul (hf 0) (reg_eval (hf (-((l : ℤ) + 1))))) hsum
      have hfinal := reg_mul (reg_prod (Finset.Ioo (-((l : ℤ) + 1)) 0)
        (fun c => (factor c : LaurentSeries R)) (fun c => ((c : ℤ) : R) * (z : R))
        (fun c _ => hf c)) hS
      rw [prod_neg l] at hfinal
      have hmode : (fixedDivisorDiscreteModes z p a).coeff (-((l : ℤ) + 1)) =
          a m * (l.factorial : R) * (-(z : R)) ^ l := by
        have h := (fixedDivisorDiscreteModeCoefficients z p a).2 m
        rw [hmval] at h
        exact h
      rw [hmode, hM]
      convert hfinal using 1
      · rw [Finsupp.sum, ← Finset.mul_sum (s := a.support), ← mul_add]
        ring
      · simp
        ring
    · obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      have hM : ((iritaniChernMultiplier factor (l : ℤ) : (LaurentSeries R)ˣ) :
          LaurentSeries R) = ∏ c ∈ Finset.Ioc (0 : ℤ) l,
            (↑(factor c)⁻¹ : LaurentSeries R) := by
        unfold iritaniChernMultiplier
        rw [ite_eq_right (by omega)]
        split_ifs with h0
        · have hl : l = 0 := by omega
          subst hl
          simp
        · rw [← Finset.prod_inv_distrib, Units.coe_prod]
      have hMreg := reg_prod (Finset.Ioc (0 : ℤ) l)
        (fun c => (↑(factor c)⁻¹ : LaurentSeries R))
        (fun c => algebraMap ℚ R ((c : ℤ) : ℚ)⁻¹ * (↑(z⁻¹) : R))
        (fun c hc => hinv c (by have := (Finset.mem_Ioc.1 hc).1; omega))
      rw [prod_pos l] at hMreg
      have hsum : Reg (∑ k ∈ a.support, HahnSeries.C (a k) *
          (↑((factor ((l : ℤ) + k.val))⁻¹) : LaurentSeries R))
          (∑ k ∈ a.support, a k *
            (algebraMap ℚ R (((l : ℤ) + k.val : ℤ) : ℚ)⁻¹ * (↑(z⁻¹) : R))) := by
        refine reg_sum _ _ _ fun k _ => reg_mul (reg_C _) (hinv _ ?_)
        have : 0 < ((k : ℕ) : ℤ) := by exact_mod_cast k.pos
        omega
      have hfinal := reg_mul hMreg (reg_add (reg_eval (hf (l : ℤ))) hsum)
      have hmode := (fixedDivisorDiscreteModeCoefficients z p a).1 l
      rw [hM]
      convert hfinal using 1
      · rfl
      refine hmode.trans ?_
      have hs : (a.sum fun k b => b * (↑(z⁻¹) : R) *
          algebraMap ℚ R ((l : ℚ) + k.val)⁻¹) =
          ∑ k ∈ a.support, a k *
            (algebraMap ℚ R (((l : ℤ) + k.val : ℤ) : ℚ)⁻¹ * (↑(z⁻¹) : R)) := by
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        push_cast
        ring
      rw [hs]
      push_cast
      ring
  intro g
  have hg : Reg g ((fixedDivisorDiscreteModes z p a).coeff n) := by
    refine key _ ?_ ?_
    · intro j
      by_cases hj : j = 0
      · subst hj
        refine (hReg _ _).2 ⟨PowerSeries.X, ?_, by simp⟩
        simp [HahnSeries.ofPowerSeries_X]
      · refine (hReg _ _).2 ⟨PowerSeries.C (algebraMap ℚ R (j : ℚ) * (z : R)) + PowerSeries.X,
          ?_, by simp⟩
        simp [hj]
    · intro j hj
      refine (hReg _ _).2 ⟨PowerSeries.invOfUnit
        (PowerSeries.C (algebraMap ℚ R (j : ℚ) * (z : R)) + PowerSeries.X)
        (Units.map (algebraMap ℚ R).toMonoidHom (Units.mk0 (j : ℚ) (by exact_mod_cast hj)) * z),
        ?_, ?_⟩
      · simp [hj]
        rfl
      · simp [mul_comm]
  exact reg_coeff hg

/-- Exponential factorization of the discrete series at zero. -/
@[blueprint "fixed_divisor_discrete_laurent_factorization"]
theorem fixedDivisorDiscreteLaurentFactorization {R : Type*} [CommRing R] [Algebra ℚ R]
    (z : Rˣ) (p : Polynomial R) (a : ℕ+ →₀ R) :
    fixedDivisorDiscreteModes z p a =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.rescale (↑(z⁻¹) : R) (PowerSeries.exp R)) *
        LaurentPolynomial.toLaurentSeries (fixedDivisorNormalizedLaurentPolynomial (z : R) p a) := by
  classical
  obtain ⟨zi, hzi⟩ : ∃ zi : R, zi = (↑(z⁻¹) : R) := ⟨_, rfl⟩
  have hzzi : (z : R) * zi = 1 := by rw [hzi]; exact z.mul_inv
  rw [← hzi]
  obtain ⟨E, hE⟩ : ∃ E : LaurentSeries R, E =
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.rescale zi (PowerSeries.exp R)) := ⟨_, rfl⟩
  rw [← hE]
  -- Coefficients of the exponential.
  have Eneg : ∀ m : ℤ, m < 0 → E.coeff m = 0 := by
    intro m hm
    rw [hE, HahnSeries.ofPowerSeries_apply]
    apply HahnSeries.embDomain_of_notMem_range
    rintro ⟨r, hr⟩
    change (r : ℤ) = m at hr
    omega
  have Enat : ∀ m : ℕ, E.coeff (m : ℤ) =
      zi ^ m * algebraMap ℚ R (m.factorial : ℚ)⁻¹ := by
    intro m
    rw [hE, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_rescale,
      PowerSeries.coeff_exp, one_div]
  -- Coefficient extraction as an additive map on Laurent polynomials.
  let L : ℤ → LaurentPolynomial R →+ R := fun n =>
    { toFun := fun P => (E * LaurentPolynomial.toLaurentSeries P).coeff n
      map_zero' := by simp
      map_add' := by intro x y; simp [mul_add] }
  have Lmono : ∀ (c : R) (m n : ℤ),
      L n (LaurentPolynomial.C c * LaurentPolynomial.T m) = E.coeff (n - m) * c := by
    intro c m n
    change (E * LaurentPolynomial.toLaurentSeries
      (LaurentPolynomial.C c * LaurentPolynomial.T m)).coeff n = _
    rw [← LaurentPolynomial.single_eq_C_mul_T, LaurentPolynomial.toLaurentSeries_single,
      HahnSeries.coeff_mul_single]
  -- The simple-pole coefficient, by the recurrence in the pole order.
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℤ → R, ∀ K n, c K n =
      ∑ i ∈ Finset.range (K + 1),
        (K.descFactorial i : R) * (-(z : R)) ^ i * E.coeff (n + i + 1) := ⟨_, fun _ _ => rfl⟩
  have crec : ∀ K n, c (K + 1) n =
      E.coeff (n + 1) - ((K : R) + 1) * z * c K (n + 1) := by
    intro K n
    rw [hc, hc, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.descFactorial_zero, pow_zero, Nat.cast_one, one_mul, Nat.cast_zero, add_zero]
    rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.succ_descFactorial_succ]
    have idx : n + ((i + 1 : ℕ) : ℤ) + 1 = n + 1 + i + 1 := by push_cast; ring
    rw [idx]
    push_cast
    ring
  have cnat : ∀ K (m : ℕ), c K (m : ℤ) =
      zi ^ (m + 1) * algebraMap ℚ R (((m : ℚ) + K + 1)⁻¹ * (m.factorial : ℚ)⁻¹) := by
    intro K
    induction K with
    | zero =>
      intro m
      rw [hc, Finset.sum_range_one]
      have idx : (m : ℤ) + ((0 : ℕ) : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      simp only [Nat.descFactorial_zero, pow_zero, Nat.cast_one, one_mul]
      rw [idx, Enat]
      congr 2
      rw [Nat.factorial_succ]
      push_cast
      rw [mul_inv]
      simp
    | succ K ih =>
      intro m
      rw [crec]
      have idx : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [idx, Enat, ih (m + 1)]
      have hq : (((m + 1).factorial : ℕ) : ℚ)⁻¹ - ((K : ℚ) + 1) *
          ((((m + 1 : ℕ) : ℚ) + K + 1)⁻¹ * (((m + 1).factorial : ℕ) : ℚ)⁻¹) =
          ((m : ℚ) + ((K + 1 : ℕ) : ℚ) + 1)⁻¹ * (m.factorial : ℚ)⁻¹ := by
        rw [Nat.factorial_succ]
        push_cast
        have h1 : (m : ℚ) + 1 ≠ 0 := by positivity
        have h2 : (m : ℚ) + 1 + K + 1 ≠ 0 := by positivity
        have h3 : (m.factorial : ℚ) ≠ 0 := by positivity
        have h4 : (m : ℚ) + (K + 1) + 1 ≠ 0 := by positivity
        field_simp
        ring
      have hq' := congrArg (algebraMap ℚ R) hq
      rw [map_sub, map_mul, map_add, map_natCast, map_one] at hq'
      linear_combination zi ^ (m + 1) * hq' -
        ((K : R) + 1) * algebraMap ℚ R
          ((((m + 1 : ℕ) : ℚ) + K + 1)⁻¹ * (((m + 1).factorial : ℕ) : ℚ)⁻¹) * zi ^ (m + 1) * hzzi
  have cneg : ∀ K (n : ℤ), n < 0 → c K n =
      if n = -((K : ℤ) + 1) then (K.factorial : R) * (-(z : R)) ^ K else 0 := by
    intro K
    induction K with
    | zero =>
      intro n hn
      rw [hc, Finset.sum_range_one]
      have e : n + ((0 : ℕ) : ℤ) + 1 = n + 1 := by simp
      simp only [Nat.descFactorial_zero, pow_zero, Nat.cast_one, one_mul, e]
      by_cases h : n = -1
      · subst h
        have h0 := Enat 0
        simpa using h0
      · rw [ite_eq_right (by push_cast; omega)]
        exact Eneg _ (by omega)
    | succ K ih =>
      intro n hn
      rw [crec]
      by_cases h : n = -1
      · subst h
        have e0 : (-1 : ℤ) + 1 = ((0 : ℕ) : ℤ) := by norm_num
        have hK : ((K : R) + 1) * algebraMap ℚ R ((K : ℚ) + 1)⁻¹ = 1 := by
          have h0 : (K : ℚ) + 1 ≠ 0 := by positivity
          have h1 := congrArg (algebraMap ℚ R) (mul_inv_cancel₀ h0)
          simpa using h1
        rw [e0, Enat, cnat K 0, ite_eq_right (by push_cast; omega)]
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, mul_one, pow_zero, map_one,
          zero_add, pow_one, Nat.cast_zero]
        linear_combination -(algebraMap ℚ R ((K : ℚ) + 1)⁻¹) * ((K : R) + 1) * hzzi - hK
      · have hn1 : n + 1 < 0 := by omega
        rw [Eneg _ hn1, ih _ hn1]
        by_cases hk : n + 1 = -((K : ℤ) + 1)
        · rw [ite_eq_left hk, ite_eq_left (by push_cast; omega), Nat.factorial_succ]
          push_cast
          ring
        · rw [ite_eq_right hk, ite_eq_right (by push_cast; omega)]
          ring
  let f : ℕ → R → LaurentPolynomial R := fun j b => ∑ i ∈ Finset.range (j + 1),
    LaurentPolynomial.C (b * (Nat.stirlingSecond j i : R) * (z : R) ^ (j - i)) *
      LaurentPolynomial.T (i : ℤ)
  let g : ℕ+ → R → LaurentPolynomial R := fun k b => ∑ i ∈ Finset.range k.val,
    LaurentPolynomial.C (b * ((k.val - 1).descFactorial i : R) * (-(z : R)) ^ i) *
      LaurentPolynomial.T (-(i : ℤ) - 1)
  have hsplit : ∀ n, (E * LaurentPolynomial.toLaurentSeries
      (fixedDivisorNormalizedLaurentPolynomial (z : R) p a)).coeff n =
      L n (p.sum f) + L n (a.sum g) := fun n => by
    rw [← map_add]
    rfl
  have Lg : ∀ (k : ℕ+) (b : R) (n : ℤ), L n (g k b) = b * c (k.val - 1) n := by
    intro k b n
    change L n (∑ i ∈ Finset.range k.val, _) = _
    rw [map_sum, hc, Finset.mul_sum,
      show Finset.range k.val = Finset.range (k.val - 1 + 1) by rw [Nat.sub_add_cancel k.pos]]
    apply Finset.sum_congr rfl
    intro i _
    rw [Lmono]
    have idx : n - (-(i : ℤ) - 1) = n + i + 1 := by ring
    rw [idx]
    ring
  have polyNat : ∀ n : ℕ, L (n : ℤ) (p.sum f) =
      p.eval ((n : R) * z) * zi ^ n * algebraMap ℚ R (n.factorial : ℚ)⁻¹ := by
    intro n
    rw [Polynomial.sum_def, map_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.sum_mul,
      Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    change L (n : ℤ) (∑ i ∈ Finset.range (j + 1), _) = _
    rw [map_sum]
    have hpow := TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval (R := R) j (n : R)
    simp only [descPochhammer_eval_eq_descFactorial] at hpow
    rw [mul_pow, hpow, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Lmono]
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hin : i ≤ n
    · have idx : (n : ℤ) - i = ((n - i : ℕ) : ℤ) := by omega
      rw [idx, Enat]
      have hfacQ : (((n - i).factorial : ℕ) : ℚ) * (n.descFactorial i : ℚ) = n.factorial := by
        exact_mod_cast Nat.factorial_mul_descFactorial hin
      have hd : (n.descFactorial i : ℚ) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hfacQ
        exact (Nat.cast_ne_zero.mpr n.factorial_ne_zero) hfacQ.symm
      have hf : ((n - i).factorial : ℚ) ≠ 0 := by positivity
      have hfac : algebraMap ℚ R (((n - i).factorial : ℕ) : ℚ)⁻¹ =
          (n.descFactorial i : R) * algebraMap ℚ R (n.factorial : ℚ)⁻¹ := by
        rw [← map_natCast (algebraMap ℚ R) (n.descFactorial i), ← map_mul]
        congr 1
        rw [← hfacQ]
        field_simp
      have hzi' : (z : R) ^ i * zi ^ i = 1 := by rw [← mul_pow, hzzi, one_pow]
      have hzpow : zi ^ (n - i) * (z : R) ^ (j - i) = (z : R) ^ j * zi ^ n := by
        calc zi ^ (n - i) * (z : R) ^ (j - i)
            = zi ^ (n - i) * (z : R) ^ (j - i) * ((z : R) ^ i * zi ^ i) := by rw [hzi', mul_one]
          _ = (z : R) ^ (j - i + i) * zi ^ (n - i + i) := by ring
          _ = (z : R) ^ j * zi ^ n := by
            rw [Nat.sub_add_cancel hij, Nat.sub_add_cancel hin]
      rw [hfac]
      linear_combination (p.coeff j * (Nat.stirlingSecond j i : R) * (n.descFactorial i : R) *
        algebraMap ℚ R (n.factorial : ℚ)⁻¹) * hzpow
    · rw [Eneg _ (by omega), Nat.descFactorial_of_lt (by omega)]
      simp
  have polyNeg : ∀ n : ℤ, n < 0 → L n (p.sum f) = 0 := by
    intro n hn
    rw [Polynomial.sum_def, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    change L n (∑ i ∈ Finset.range (j + 1), _) = 0
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Lmono, Eneg _ (by omega), zero_mul]
  have poleNat : ∀ n : ℕ, L (n : ℤ) (a.sum g) =
      a.sum (fun k b => b * zi * algebraMap ℚ R ((n : ℚ) + k.val)⁻¹) * zi ^ n *
        algebraMap ℚ R (n.factorial : ℚ)⁻¹ := by
    intro n
    rw [Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [Lg, cnat]
    have h1 : 1 ≤ k.val := k.pos
    have hk : (n : ℚ) + ((k.val - 1 : ℕ) : ℚ) + 1 = n + k.val := by
      rw [Nat.cast_sub h1]
      push_cast
      ring
    rw [hk, map_mul]
    ring
  have poleNeg : ∀ k : ℕ+, L (-(k.val : ℤ)) (a.sum g) =
      a k * ((k.val - 1).factorial : R) * (-(z : R)) ^ (k.val - 1) := by
    intro k
    have hneg : -(k.val : ℤ) < 0 := by
      have : 0 < (k.val : ℤ) := by exact_mod_cast k.property
      omega
    rw [Finsupp.sum, map_sum]
    have hterm : ∀ l ∈ a.support, L (-(k.val : ℤ)) (g l (a l)) =
        if l = k then a k * ((k.val - 1).factorial : R) * (-(z : R)) ^ (k.val - 1) else 0 := by
      intro l _
      have hl1 : ((l.val - 1 : ℕ) : ℤ) + 1 = l.val := by
        have := l.pos
        omega
      rw [Lg, cneg _ _ hneg, hl1]
      by_cases hl : l = k
      · subst hl
        rw [ite_eq_left rfl, ite_eq_left rfl]
        ring
      · rw [ite_eq_right, ite_eq_right hl, mul_zero]
        intro h
        apply hl
        apply PNat.eq
        omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Finsupp.notMem_support_iff.mp h]
      ring
  ext n
  rw [hsplit n]
  cases n with
  | ofNat n =>
    have hcoeff := (fixedDivisorDiscreteModeCoefficients z p a).1 n
    rw [← hzi] at hcoeff
    change (fixedDivisorDiscreteModes z p a).coeff (n : ℤ) = L (n : ℤ) _ + L (n : ℤ) _
    rw [hcoeff, polyNat, poleNat]
    ring
  | negSucc n =>
    let k : ℕ+ := ⟨n + 1, Nat.succ_pos _⟩
    have idx : Int.negSucc n = -(k.val : ℤ) := by dsimp [k]; omega
    have hneg : -(k.val : ℤ) < 0 := by
      have : 0 < (k.val : ℤ) := by exact_mod_cast k.property
      omega
    rw [idx, (fixedDivisorDiscreteModeCoefficients z p a).2 k, polyNeg _ hneg, poleNeg, zero_add]

/-- The two Gaussian expansions at infinity of the explicit finite polynomial. -/
@[blueprint "fixed_divisor_stationary_laurent_factorization"]
theorem fixedDivisorStationaryLaurentFactorization {R : Type*} [CommRing R] [Algebra ℚ R]
    (z : Rˣ) (p : Polynomial R) (a : ℕ+ →₀ R) :
    let P := fixedDivisorNormalizedLaurentPolynomial (z : R) p a
    let atInfinity := LaurentPolynomial.toLaurentSeries (LaurentPolynomial.invert P)
    iritaniFormalGaussianStationaryTransform z none
        (fixedDivisorPoleLaurentExpansion (-1) z 0 p a) = -Polynomial.C atInfinity ∧
      ∀ D : {d : R // IsNilpotent d},
        let exponent := Polynomial.C (algebraMap R (LaurentSeries R) (D.val * (↑(z⁻¹) : R))) *
          Polynomial.X
        iritaniFormalGaussianStationaryTransform z (some D)
            (fixedDivisorPoleLaurentExpansion 1 z (-D.val) p a) =
          IsNilpotent.exp exponent * Polynomial.C atInfinity := by
  intro P atInfinity
  refine ⟨?_, ?_⟩
  · exact congrArg (fun x => -Polynomial.C x)
      (stationaryGaussianSeries_laurent_value (-1 : ℚˣ) (-1 : Rˣ) z (by simp) 0 p a)
  · intro D exponent
    exact congrArg (fun x => IsNilpotent.exp exponent * Polynomial.C x)
      (stationaryGaussianSeries_laurent_value (1 : ℚˣ) (1 : Rˣ) z (by simp) (-D.val) p a)

/-- Iritani's rank-one comparison, coefficient by coefficient on the two
shifted-pole modules. The single Laurent polynomial expands at zero on the
discrete side and at infinity on the stationary side. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching"]
theorem fixedDivisorFormalMatching
    {R : Type*} [CommRing R] [Algebra ℚ R] (z : Rˣ)
    (p : Polynomial R) (a : ℕ+ →₀ R) :
    let modes := fixedDivisorDiscreteModes z p a
    (∀ n : ℤ, let g := fixedDivisorShiftedKirwanGerm z p a n
      (∀ j : ℤ, j < 0 → g.coeff j = 0) ∧ g.coeff 0 = modes.coeff n) ∧
    ∃ P : LaurentPolynomial R,
      let atZero := LaurentPolynomial.toLaurentSeries P
      let atInfinity := LaurentPolynomial.toLaurentSeries (LaurentPolynomial.invert P)
      let exponential := HahnSeries.ofPowerSeries ℤ R
        (PowerSeries.rescale (↑(z⁻¹) : R) (PowerSeries.exp R))
      modes = exponential * atZero ∧
      iritaniFormalGaussianStationaryTransform z none
        (fixedDivisorPoleLaurentExpansion (-1) z 0 p a) = -Polynomial.C atInfinity ∧
      ∀ D : {d : R // IsNilpotent d},
        let exponent := Polynomial.C (algebraMap R (LaurentSeries R) (D.val * (↑(z⁻¹) : R))) *
          Polynomial.X
        iritaniFormalGaussianStationaryTransform z (some D)
          (fixedDivisorPoleLaurentExpansion 1 z (-D.val) p a) =
          IsNilpotent.exp exponent * Polynomial.C atInfinity := by
  exact ⟨fixedDivisorShiftedGermCoefficients z p a,
    fixedDivisorNormalizedLaurentPolynomial (z : R) p a,
    fixedDivisorDiscreteLaurentFactorization z p a,
    fixedDivisorStationaryLaurentFactorization z p a⟩

end HodgeAtoms
