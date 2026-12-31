module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import TauCeti.RingTheory.NovikovSeries.Multiplication
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false
local notation "𝕃" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e ")" =>
  TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries p (AlgHom.id 𝕃 𝕃)) _ e

/-- For a signed Novikov product with a loop-degree-zero second factor, the convolution over
right curve class, right Laurent exponent and right bulk monomial has finite support and equals
the coefficient of the product at an odd-squarefree bulk monomial. -/
theorem descendantLoop_product_coefficient
    {K Λ : Type} [LinearOrder K] [AddCommGroup Λ]
    (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (x y : 𝒮(p, energy))
    (hy : ∀ (d : D) (m : K →₀ ℕ) (k w : ℤ), w ≠ 0 →
      ((((y.coeff d).coeff m).coeff k).coeff w) = 0)
    (d : D) (m : K →₀ ℕ) (k w : ℤ) (hm : TauCeti.OddSquarefree p m) :
    let get (a : 𝒮(p, energy)) (l : Λ × ℤ) (u : K →₀ ℕ) (e : ℤ) : ℂ :=
      if h : l.1 ∈ D then ((((a.coeff ⟨l.1, h⟩).coeff u).coeff l.2).coeff e) else 0
    let term (s : (Λ × ℤ) × (K →₀ ℕ)) : ℂ :=
      if s.2 ≤ m then
        (-1 : ℂ) ^ TauCeti.koszulExponent p (m - s.2) s.2 *
          (get x ((d.1, k) - s.1) (m - s.2) (w + 1) * get y s.1 s.2 0)
      else 0
    Function.HasFiniteSupport term ∧
      (((((x * y).coeff d).coeff m).coeff k).coeff (w + 1)) = ∑ᶠ s, term s := by
  intro get term
  classical
  let coef (a : 𝒮(p, energy)) (d : D) (m : K →₀ ℕ) (k z : ℤ) : ℂ :=
    ((((a.coeff d).coeff m).coeff k).coeff z)
  let A := LaurentSeries (LaurentPolynomial ℂ)
  let constA : ℂ → A := fun c => HahnSeries.C (LaurentPolynomial.C c)
  have hconstA_neg_one : constA (-1) = -1 := by simp [constA]
  have hconstA_mul : ∀ (c : ℂ) (f : A) (k : ℤ),
      (constA c * f).coeff k = LaurentPolynomial.C c * f.coeff k := by
    intro c f k
    change ((HahnSeries.C (LaurentPolynomial.C c)) * f).coeff k = _
    rw [HahnSeries.C_apply, HahnSeries.coeff_single_mul, sub_zero]
  have hneg_one_unit_smul : ∀ (x : A), ((-1 : ℤˣ) • x) = -x := by
    intro x
    simp
  have hunit_smul : ∀ (n : ℕ) (x : A),
      (((-1 : ℤˣ) ^ n) • x) = constA ((-1 : ℂ) ^ n) * x := by
    intro n
    induction n with
    | zero => intro x; simp [constA]
    | succ n ih =>
        intro x
        rw [pow_succ, mul_smul, ih, hneg_one_unit_smul]
        conv_rhs => rw [pow_succ]
        have hcm : constA ((-1 : ℂ) ^ n * -1)
            = constA ((-1 : ℂ) ^ n) * constA (-1) := by
          dsimp only [constA]
          simp only [map_mul]
        rw [hcm, hconstA_neg_one]
        ring
  change Function.HasFiniteSupport term ∧
    coef (x * y) d m k (w + 1) = ∑ᶠ s, term s
  let I := (D × D) × (K →₀ ℕ) × (K →₀ ℕ)
  let X (q : I) : A := (x.coeff q.1.1).coeff q.2.1
  let Y (q : I) : A := (y.coeff q.1.2).coeff q.2.2
  let T : Finset I := (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset ×ˢ
    Finset.HasAntidiagonal.antidiagonal m
  let U (q : I) := Finset.antidiagonal (X q).isPWO_support (Y q).isPWO_support k
  let f (q : Σ _ : I, ℤ × ℤ) := ((q.1.1.2.val, q.2.2), q.1.2.2)
  have hi : Set.InjOn f ↑(T.sigma U) := by
    rintro ⟨⟨⟨d1,d2⟩,u,v⟩,a,b⟩ h ⟨⟨⟨d3,d4⟩,w,t⟩,c,g⟩ h' he
    have h1 := Finset.mem_sigma.mp h
    have h2 := Finset.mem_sigma.mp h'
    have h1p := Finset.mem_product.mp h1.1
    have h2p := Finset.mem_product.mp h2.1
    have h1s : d1 + d2 = d ∧ x.coeff d1 ≠ 0 ∧ y.coeff d2 ≠ 0 := by
      simpa using (Set.Finite.mem_toFinset _).mp h1p.1
    have h2s : d3 + d4 = d ∧ x.coeff d3 ≠ 0 ∧ y.coeff d4 ≠ 0 := by
      simpa using (Set.Finite.mem_toFinset _).mp h2p.1
    have hu : u + v = m := Finset.HasAntidiagonal.mem_antidiagonal.mp h1p.2
    have hw : w + t = m := Finset.HasAntidiagonal.mem_antidiagonal.mp h2p.2
    have ha : a + b = k := by
      rcases Finset.mem_antidiagonal.mp h1.2 with ⟨-, -, hs⟩
      exact hs
    have hc : c + g = k := by
      rcases Finset.mem_antidiagonal.mp h2.2 with ⟨-, -, hs⟩
      exact hs
    have h₂ : d2 = d4 := Subtype.ext (congrArg (fun x => x.1.1) he)
    have hb : b = g := congrArg (fun x => x.1.2) he
    have hv : v = t := congrArg Prod.snd he
    subst d4 g t
    have : d1 = d3 := add_right_cancel (h1s.1.trans h2s.1.symm)
    have : u = w := add_right_cancel (hu.trans hw.symm)
    have : a = c := add_right_cancel (ha.trans hc.symm)
    subst d3 w c
    rfl
  have hsub : Function.support term ⊆ ↑((T.sigma U).image f) := by
    rintro ⟨⟨l, k2⟩, u⟩ h
    change term ((l, k2), u) ≠ 0 at h
    by_cases hu : u ≤ m
    · by_cases hl : l ∈ D
      · by_cases hd : d.val - l ∈ D
        · let d1 : D := ⟨d.val - l, hd⟩
          let d2 : D := ⟨l, hl⟩
          let q : I := ((d1, d2), (m - u, u))
          have hxy : (-1 : ℂ) ^ TauCeti.koszulExponent p (m - u) u *
              (coef x d1 (m - u) (k - k2) (w + 1) *
                coef y d2 u k2 0) ≠ 0 := by
            simpa only [term, hu, ite_true, get, Prod.mk_sub_mk, dite_eq_left hd,
              dite_eq_left hl, d1, d2] using h
          have hxcoeff : coef x d1 (m - u) (k - k2) (w + 1) ≠ 0 :=
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hxy).2).1
          have hycoeff : coef y d2 u k2 0 ≠ 0 :=
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hxy).2).2
          have hx : (X q).coeff (k - k2) ≠ 0 := by
            intro h0
            apply hxcoeff
            dsimp only [coef, X]
            rw [h0]
            simp
          have hy0 : (Y q).coeff k2 ≠ 0 := by
            intro h0
            apply hycoeff
            dsimp only [coef, Y]
            rw [h0]
            simp
          have hS : (d1, d2) ∈
              (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset :=
            (Set.Finite.mem_toFinset _).mpr
              ⟨Subtype.ext (sub_add_cancel _ _),
                (by intro h0; exact hx (by simp [X, q, h0])),
                (by intro h0; exact hy0 (by simp [Y, q, h0]))⟩
          have hB : (m - u, u) ∈ Finset.HasAntidiagonal.antidiagonal m :=
            Finset.HasAntidiagonal.mem_antidiagonal.mpr (tsub_add_cancel_of_le hu)
          have hUm : (k - k2, k2) ∈ U q := by
            apply Finset.mem_antidiagonal.mpr
            exact ⟨hx, hy0, sub_add_cancel _ _⟩
          refine Finset.mem_image.mpr ⟨⟨q, (k - k2, k2)⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_product.mpr ⟨hS, hB⟩, hUm⟩, ?_⟩
          rfl
        · exact (h (by simp [term, get, hl, hd])).elim
      · exact (h (by simp [term, get, hl])).elim
    · exact (h (by simp [term, hu])).elim
  have hsup_sum : ∀ (t : Finset (D × D))
      (g : D × D → TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) (m : K →₀ ℕ),
      (∑ q ∈ t, g q).coeff m = ∑ q ∈ t, (g q).coeff m := by
    intro t g m
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          TauCeti.SuperMvPowerSeries.coeff_add, ih]
  have hLP_add : ∀ (f g : LaurentPolynomial ℂ) (w : ℤ),
      (f + g).coeff w = f.coeff w + g.coeff w := by
    intro f g w
    simp
  have hLP_sum : ∀ {α : Type} (t : Finset α) (g : α → LaurentPolynomial ℂ) (w : ℤ),
      (∑ q ∈ t, g q).coeff w = ∑ q ∈ t, (g q).coeff w := by
    intro α t g w
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hLP_add, ih]
  have hyY : ∀ (qD : D × D) (qM : (K →₀ ℕ) × (K →₀ ℕ)) (k2 : ℤ),
      (Y (qD, qM)).coeff k2 =
        LaurentPolynomial.C (((Y (qD, qM)).coeff k2).coeff 0) := by
    intro qD qM k2
    apply LaurentPolynomial.ext
    intro e
    rw [LaurentPolynomial.C_apply]
    by_cases he : e = 0
    · subst he
      simp
    · simp only [he, ite_false]
      have hzero : (((Y (qD, qM)).coeff k2).coeff e) = 0 := by
        dsimp only [Y]
        exact hy qD.2 qM.2 k2 e he
      rw [hzero]
  have hcoef_expand : coef (x * y) d m k (w + 1) =
      ∑ qD ∈ (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset,
        ∑ qM ∈ Finset.HasAntidiagonal.antidiagonal m,
          ∑ ab ∈ Finset.antidiagonal
              ((x.coeff qD.1).coeff qM.1).isPWO_support
              ((y.coeff qD.2).coeff qM.2).isPWO_support k,
            ((-1 : ℂ) ^ TauCeti.koszulExponent p qM.1 qM.2) *
              (coef x qD.1 qM.1 ab.1 (w + 1) * coef y qD.2 qM.2 ab.2 0) := by
    dsimp only [coef]
    let Sfin := (TauCeti.NovikovSeries.finite_setOf_add_eq x y d).toFinset
    have hSprop : ∀ q ∈ Sfin, q.1 + q.2 = d := by
      intro q hq
      exact ((Set.Finite.mem_toFinset _).mp hq).1
    have hSmem : ∀ u' v', u' + v' = d → x.coeff u' ≠ 0 → y.coeff v' ≠ 0 →
        (u', v') ∈ Sfin := by
      intro u' v' huv hu hv
      exact (Set.Finite.mem_toFinset _).mpr ⟨huv, hu, hv⟩
    rw [TauCeti.NovikovSeries.coeff_mul_eq_sum (s := Sfin) hSprop hSmem]
    rw [hsup_sum Sfin (fun q => x.coeff q.1 * y.coeff q.2) m]
    rw [HahnSeries.coeff_sum]
    rw [hLP_sum]
    refine Finset.sum_congr rfl fun qD hqD => ?_
    rw [superCoeff_mul (x.coeff qD.1) (y.coeff qD.2) hm]
    rw [HahnSeries.coeff_sum]
    rw [hLP_sum]
    refine Finset.sum_congr rfl fun qM hqM => ?_
    rw [hunit_smul, hconstA_mul, LaurentPolynomial.coeff_C_mul]
    rw [HahnSeries.coeff_mul]
    rw [hLP_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ab hab => ?_
    rw [hyY qD qM ab.2]
    rw [LaurentPolynomial.C_apply]
    simp only [ite_true]
    rw [show ((x.coeff qD.1).coeff qM.1).coeff ab.1 *
          LaurentPolynomial.C (((Y (qD, qM)).coeff ab.2).coeff 0)
        = LaurentPolynomial.C (((Y (qD, qM)).coeff ab.2).coeff 0) *
          ((x.coeff qD.1).coeff qM.1).coeff ab.1 from mul_comm _ _]
    rw [LaurentPolynomial.coeff_C_mul]
    ring
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, Finset.sum_image hi, Finset.sum_sigma]
  rw [hcoef_expand]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun qD hqD => Finset.sum_congr rfl fun qM hqM =>
    Finset.sum_congr rfl fun ab hab => ?_
  have hddS : qD.1 + qD.2 = d ∧ x.coeff qD.1 ≠ 0 ∧ y.coeff qD.2 ≠ 0 := by
    simpa using (Set.Finite.mem_toFinset _).mp hqD
  have hdd : qD.1 + qD.2 = d := hddS.1
  have hmm : qM.1 + qM.2 = m :=
    Finset.HasAntidiagonal.mem_antidiagonal.mp hqM
  have hkk : ab.1 + ab.2 = k := by
    rcases Finset.mem_antidiagonal.mp hab with ⟨-, -, hs⟩
    exact hs
  have hddv : qD.1.val + qD.2.val = d.val := congrArg Subtype.val hdd
  have hle : qM.2 ≤ m := by
    rw [← hmm]
    exact le_add_left le_rfl
  have hsubst1 : d.1 - qD.2.val = qD.1.val := by
    rw [← hddv]
    exact add_sub_cancel_right _ _
  have hsubst2 : m - qM.2 = qM.1 := by
    rw [← hmm]
    exact add_tsub_cancel_right _ _
  have hsubst3 : k - ab.2 = ab.1 := by
    rw [← hkk]
    exact add_sub_cancel_right _ _
  have hxmem : (d.1 - qD.2.val) ∈ D := by
    rw [hsubst1]
    exact qD.1.property
  have hxmem' : ((d.1, k) - (qD.2.val, ab.2)).1 ∈ D := by
    simpa only [Prod.mk_sub_mk, hsubst1] using hxmem
  simp only [term, f, get, hle, ite_true, Prod.mk_sub_mk, dite_eq_left qD.1.property,
    dite_eq_left qD.2.property, hsubst1, hsubst2, hsubst3, coef, Subtype.coe_eta]

end HodgeAtoms
