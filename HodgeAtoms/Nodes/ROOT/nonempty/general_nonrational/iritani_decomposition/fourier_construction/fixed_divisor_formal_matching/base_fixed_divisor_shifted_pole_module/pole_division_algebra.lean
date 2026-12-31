module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_division_expansion
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

theorem presentation_pole_division (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (k : ℕ)
      (v : LocalizedBorelLoopCohomology F ℂ)
      (p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (c : ℕ+ →₀ LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      FixedDivisorBorelPartialFractionPresentation F
        (fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F) v p c →
      (∀ j ∈ c.support, (j : ℕ) ≤ k) →
      ∃ p' c', FixedDivisorBorelPartialFractionPresentation F
        (fun j : ℕ+ => localizedLambda F - ((j : ℕ) : ℂ) • localizedZ F)
        (-(Ring.inverse (localizedLambda F - ((k + 1 : ℕ) : ℂ) • localizedZ F)) * v) p' c' ∧
        (∀ j ∈ c'.support, (j : ℕ) ≤ k + 1) := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro k v p c hpres hsupp
  rw [fixedDivisorBorelPartialFractionPresentation_def F] at hpres
  obtain ⟨hunit, hv_eq⟩ := hpres
  let L := LocalizedBorelLoopCohomology F ℂ
  let LP := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let ev := fixedDivisorBorelLaurentEvaluation F
  let lam : L := localizedLambda F
  let zl : L := localizedZ F
  let n : ℕ := k + 1
  let den : ℕ+ → L := fun j => lam - ((j : ℕ) : ℂ) • zl
  let x : L := lam - ((n : ℕ) : ℂ) • zl
  let nz : L := ((n : ℕ) : ℂ) • zl
  let d : ℕ → LP := fun i =>
    LaurentPolynomial.C ((((n : ℕ) : ℂ) ^ i) • (1 : OrdinaryCohomologyRing F ℂ)) *
      LaurentPolynomial.T (i : ℤ)
  let dInv : ℕ+ → LP := fun j =>
    LaurentPolynomial.C (((((n : ℕ) - (j : ℕ) : ℕ) : ℂ)⁻¹) •
      (1 : OrdinaryCohomologyRing F ℂ)) * LaurentPolynomial.T (-1)
  -- centrality helpers
  have hcentral_lam : ∀ y : L, Commute lam y := by
    intro y
    dsimp only [lam]
    rw [localizedLambda_def F]
    exact Algebra.commutes _ _
  have hcentral_zl : ∀ y : L, Commute zl y := by
    intro y
    dsimp only [zl]
    rw [localizedZ_def F]
    exact Algebra.commutes _ _
  have hcentral_lin : ∀ (m : ℕ) (y : L), Commute (lam - ((m : ℕ) : ℂ) • zl) y := by
    intro m y
    have h1 := hcentral_lam y
    have h2 : Commute (((m : ℕ) : ℂ) • zl) y := (hcentral_zl y).smul_left ((m : ℕ) : ℂ)
    change (lam - ((m : ℕ) : ℂ) • zl) * y = y * (lam - ((m : ℕ) : ℂ) • zl)
    rw [sub_mul, mul_sub, h1.eq, h2.eq]
  have hcentral_x : ∀ y : L, Commute x y := by
    intro y
    dsimp only [x]
    exact hcentral_lin n y
  have hcentral_nz : ∀ y : L, Commute nz y := by
    intro y
    dsimp only [nz]
    exact (hcentral_zl y).smul_left ((n : ℕ) : ℂ)
  have hcomm_inv : ∀ {a y : L}, Commute a y → IsUnit a → Commute (Ring.inverse a) y := by
    intro a y hc ha
    obtain ⟨u, rfl⟩ := ha
    rw [Ring.inverse_unit]
    change ((u⁻¹ : Lˣ) : L) * y = y * ((u⁻¹ : Lˣ) : L)
    have h1 : (((u⁻¹ : Lˣ) : L) * y) * (u : L) = y := by
      rw [mul_assoc, ← hc.eq, ← mul_assoc, Units.inv_mul, one_mul]
    calc ((u⁻¹ : Lˣ) : L) * y
        = (((u⁻¹ : Lˣ) : L) * y) * 1 := (mul_one _).symm
      _ = (((u⁻¹ : Lˣ) : L) * y) * ((u : L) * ((u⁻¹ : Lˣ) : L)) := by
            rw [Units.mul_inv]
      _ = ((((u⁻¹ : Lˣ) : L) * y) * (u : L)) * ((u⁻¹ : Lˣ) : L) :=
            (mul_assoc _ _ _).symm
      _ = y * ((u⁻¹ : Lˣ) : L) := by rw [h1]
  have hx_unit : IsUnit x := by
    have h := isUnit_neg_localizedLambda_add_smul_localizedZ F 0 (n : ℤ)
    have hneg : (-1 : ℂ) • localizedLambda F = -localizedLambda F :=
      neg_one_smul (R := ℂ) (localizedLambda F)
    have heq : ((-1 : ℂ) • localizedLambda F +
        (((0 + (n : ℤ) : ℤ) : ℂ)) • localizedZ F)
        = -(localizedLambda F - ((n : ℕ) : ℂ) • localizedZ F) := by
      rw [zero_add, Int.cast_natCast, hneg]
      abel
    rw [heq] at h
    simpa using h.neg
  have hx_inv_central : ∀ y : L, Commute (Ring.inverse x) y :=
    fun y => hcomm_inv (hcentral_x y) hx_unit
  have hzl_unit : IsUnit zl := isUnit_localizedZ F
  have hzl_inv_central : ∀ y : L, Commute (Ring.inverse zl) y :=
    fun y => hcomm_inv (hcentral_zl y) hzl_unit
  have hd : ∀ i : ℕ, ev (d i) = nz ^ i := by
    intro i
    dsimp only [d, nz]
    rw [map_mul, fixedDivisorBorelLaurentEvaluation_C_scalar F,
      fixedDivisorBorelLaurentEvaluation_T_nat F i]
    rw [smul_pow]
    rw [Algebra.smul_def (R := ℂ) (A := L) _ (1 : L), mul_one,
      Algebra.smul_def (R := ℂ) (A := L) _ (zl ^ i)]
  have hdInv : ∀ j : ℕ+, ev (dInv j) =
      (((((n : ℕ) - (j : ℕ) : ℕ) : ℂ)⁻¹) • Ring.inverse zl) := by
    intro j
    dsimp only [dInv]
    rw [map_mul, fixedDivisorBorelLaurentEvaluation_C_scalar F,
      fixedDivisorBorelLaurentEvaluation_T_neg_one F]
    rw [Algebra.smul_def (R := ℂ) (A := L) _ (1 : L), mul_one,
      Algebra.smul_def (R := ℂ) (A := L) _ (Ring.inverse zl)]
  have hload : ∀ j : ℕ+,
      (((((n : ℕ) - (j : ℕ) : ℕ) : ℂ)⁻¹) • Ring.inverse zl) = ev (dInv j) :=
    fun j => (hdInv j).symm
  have hcentral_evdInv : ∀ (j : ℕ+) (y : L), Commute (ev (dInv j)) y := by
    intro j y
    rw [hdInv j]
    exact (hzl_inv_central y).smul_left ((((n : ℕ) - (j : ℕ) : ℕ) : ℂ)⁻¹)
  have hdInv_mul : ∀ j : ℕ+, (j : ℕ) < n →
      ev (dInv j) * ((((n : ℕ) - (j : ℕ) : ℕ) : ℂ) • zl) = 1 := by
    intro j hj
    have hc : (((n : ℕ) - (j : ℕ) : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.sub_pos_of_lt hj).ne'
    rw [hdInv j]
    rw [Algebra.smul_def (R := ℂ) (A := L) _ (zl),
      Algebra.smul_def (R := ℂ) (A := L) _ (Ring.inverse zl)]
    set A : L := algebraMap ℂ L ((((n : ℕ) - (j : ℕ) : ℕ) : ℂ)⁻¹) with hA
    set B : L := algebraMap ℂ L (((n : ℕ) - (j : ℕ) : ℕ) : ℂ) with hB
    have hAB : A * B = 1 := by
      rw [hA, hB, ← map_mul, inv_mul_cancel₀ hc, map_one]
    have hBinv : Ring.inverse zl * B = B * Ring.inverse zl :=
      (Algebra.commutes (R := ℂ) (A := L) (((n : ℕ) - (j : ℕ) : ℕ) : ℂ)
        (Ring.inverse zl)).symm
    have e1 : (A * Ring.inverse zl) * (B * zl) =
        ((A * Ring.inverse zl) * B) * zl :=
      (mul_assoc (A * Ring.inverse zl) B zl).symm
    have e2 : ((A * Ring.inverse zl) * B) * zl =
        (A * (Ring.inverse zl * B)) * zl :=
      congrArg (fun t => t * zl) (mul_assoc A (Ring.inverse zl) B)
    have e3 : (A * (Ring.inverse zl * B)) * zl =
        (A * (B * Ring.inverse zl)) * zl :=
      congrArg (fun t => (A * t) * zl) hBinv
    have e4 : (A * (B * Ring.inverse zl)) * zl =
        ((A * B) * Ring.inverse zl) * zl :=
      congrArg (fun t => t * zl) (mul_assoc A B (Ring.inverse zl)).symm
    have e5 : ((A * B) * Ring.inverse zl) * zl =
        (A * B) * (Ring.inverse zl * zl) :=
      mul_assoc (A * B) (Ring.inverse zl) zl
    calc (A * Ring.inverse zl) * (B * zl)
        = ((A * Ring.inverse zl) * B) * zl := e1
      _ = (A * (Ring.inverse zl * B)) * zl := e2
      _ = (A * (B * Ring.inverse zl)) * zl := e3
      _ = ((A * B) * Ring.inverse zl) * zl := e4
      _ = (A * B) * (Ring.inverse zl * zl) := e5
      _ = 1 := by rw [hAB, Ring.inverse_mul_cancel zl hzl_unit, one_mul]
  have hdInv_mul' : ∀ j : ℕ+, (j : ℕ) < n →
      ((((n : ℕ) - (j : ℕ) : ℕ) : ℂ) • zl) * ev (dInv j) = 1 := by
    intro j hj
    rw [← (hcentral_evdInv j ((((n : ℕ) - (j : ℕ) : ℕ) : ℂ) • zl)).eq]
    exact hdInv_mul j hj
  let Q : ℕ → L := fun e =>
    ∑ i ∈ Finset.range e, lam ^ i * nz ^ (e - 1 - i)
  have hQ : ∀ e : ℕ, lam ^ e = Q e * x + nz ^ e := by
    intro e
    dsimp only [Q]
    have hxn : x + nz = lam := by
      dsimp only [x, lam, nz]
      rw [sub_add_cancel]
    have hg := Commute.geom_sum₂_mul_add (hcentral_x nz) e
    rw [hxn] at hg
    exact hg.symm
  have hcentral_Q : ∀ (e : ℕ) (y : L), Commute (Q e) y := by
    intro e y
    dsimp only [Q]
    refine Commute.sum_left _ _ _ ?_
    intro i _
    exact ((hcentral_lam y).pow_left i).mul_left
      ((hcentral_nz y).pow_left (e - 1 - i))
  let monoTerm : ℕ → ℕ → LP := fun e i => -(p.coeff e * d (e - 1 - i))
  let polyResidue : LP := ∑ e ∈ p.support, p.coeff e * d e
  let poleResidue : LP := ∑ j ∈ c.support, c j * dInv j
  let p' : Polynomial LP :=
    ∑ e ∈ p.support, ∑ i ∈ Finset.range e, Polynomial.monomial i (monoTerm e i)
  let cModified : ℕ+ →₀ LP :=
    Finsupp.onFinset c.support (fun j => c j * dInv j) (fun j hj => by
      by_contra hmem
      have h0 : c j = 0 := Finsupp.notMem_support_iff.mp hmem
      simp [h0] at hj)
  let nCoeff : LP := -(polyResidue + poleResidue)
  let c' : ℕ+ →₀ LP := cModified + Finsupp.single ⟨n, Nat.succ_pos k⟩ nCoeff
  have hsupp_c' : ∀ j ∈ c'.support, (j : ℕ) ≤ k + 1 := by
    intro j hj
    have hj' : j ∈ cModified.support ∪
        (Finsupp.single (⟨n, Nat.succ_pos k⟩ : ℕ+) nCoeff).support :=
      Finsupp.support_add hj
    rcases Finset.mem_union.mp hj' with h | h
    · have hjc : j ∈ c.support := Finsupp.support_onFinset_subset h
      have := hsupp j hjc
      omega
    · have hjeq : j = ⟨n, Nat.succ_pos k⟩ := by
        simpa using Finsupp.support_single_subset h
      subst hjeq
      simp [n]
  have hc'_unit : ∀ j ∈ c'.support, IsUnit (den j) := by
    intro j hj
    have hj' : j ∈ cModified.support ∪
        (Finsupp.single (⟨n, Nat.succ_pos k⟩ : ℕ+) nCoeff).support :=
      Finsupp.support_add hj
    rcases Finset.mem_union.mp hj' with h | h
    · have hjc : j ∈ c.support := Finsupp.support_onFinset_subset h
      exact hunit j hjc
    · have hjeq : j = ⟨n, Nat.succ_pos k⟩ := by
        simpa using Finsupp.support_single_subset h
      subst hjeq
      simpa [den, x] using hx_unit
  have hsum_poly : ∀ (s : Finset ℕ) (P : ℕ → Polynomial LP),
      (∑ e ∈ s, P e).sum (fun i b => ev b * lam ^ i) =
        ∑ e ∈ s, (P e).sum (fun i b => ev b * lam ^ i) := by
    intro s P
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Polynomial.sum_add_index _ _ _ (fun i => by simp) (fun i b c => by simp [add_mul])]
        rw [ih]
  have hsum_mono : ∀ (s : Finset ℕ) (F : ℕ → LP),
      (∑ i ∈ s, Polynomial.monomial i (F i)).sum (fun i b => ev b * lam ^ i) =
        ∑ i ∈ s, ev (F i) * lam ^ i := by
    intro s F
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha,
          Polynomial.sum_add_index _ _ _ (fun i => by simp) (fun i b c => by simp [add_mul]),
          Polynomial.sum_monomial_index _ _ (by simp), ih]
  have hp'_sum : p'.sum (fun i b => ev b * lam ^ i) =
      ∑ e ∈ p.support, ∑ i ∈ Finset.range e,
        ev (monoTerm e i) * lam ^ i := by
    dsimp only [p']
    rw [hsum_poly]
    apply Finset.sum_congr rfl
    intro e _
    exact hsum_mono _ _
  have hterm : ∀ (e : ℕ) (b : LP),
      -(Ring.inverse x) * (ev b * lam ^ e) =
        (∑ i ∈ Finset.range e, ev (-(b * d (e - 1 - i))) * lam ^ i) +
          ev (-(b * d e)) * Ring.inverse x := by
    intro e b
    have hQmul : ev b * Q e =
        ∑ i ∈ Finset.range e, ev (b * d (e - 1 - i)) * lam ^ i := by
      dsimp only [Q]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← hd (e - 1 - i)]
      have hcomm : lam ^ i * ev (d (e - 1 - i)) =
          ev (d (e - 1 - i)) * lam ^ i :=
        ((hcentral_lam (ev (d (e - 1 - i)))).pow_left i).eq
      rw [hcomm, ← mul_assoc, ← map_mul]
    have hnegQ : -(ev b * Q e) =
        ∑ i ∈ Finset.range e, ev (-(b * d (e - 1 - i))) * lam ^ i := by
      rw [hQmul, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_neg, neg_mul (ev (b * d (e - 1 - i))) (lam ^ i)]
    have hfirst : -(Ring.inverse x) * (ev b * (Q e * x)) = -(ev b * Q e) := by
      have hcomm_Qx : Q e * x = x * Q e := (hcentral_Q e x).eq
      calc -(Ring.inverse x) * (ev b * (Q e * x))
          = -(Ring.inverse x) * ((ev b * Q e) * x) := by
              rw [← mul_assoc (ev b) (Q e) x]
        _ = -(Ring.inverse x) * (x * (ev b * Q e)) := by
              congr 1
              calc (ev b * Q e) * x = ev b * (Q e * x) := mul_assoc _ _ _
                _ = ev b * (x * Q e) := by rw [hcomm_Qx]
                _ = (ev b * x) * Q e := (mul_assoc _ _ _).symm
                _ = (x * ev b) * Q e := by rw [(hcentral_x (ev b)).eq]
                _ = x * (ev b * Q e) := mul_assoc _ _ _
        _ = -(Ring.inverse x * (x * (ev b * Q e))) :=
              neg_mul (Ring.inverse x) (x * (ev b * Q e))
        _ = -((Ring.inverse x * x) * (ev b * Q e)) := by
              rw [mul_assoc (Ring.inverse x) x (ev b * Q e)]
        _ = -(ev b * Q e) := by
              rw [Ring.inverse_mul_cancel x hx_unit, one_mul]
    have hsecond : -(Ring.inverse x) * (ev b * nz ^ e) =
        ev (-(b * d e)) * Ring.inverse x := by
      have hB : ev b * nz ^ e = ev (b * d e) := by
        rw [← hd e, ← map_mul]
      calc -(Ring.inverse x) * (ev b * nz ^ e)
          = -(Ring.inverse x) * ev (b * d e) := by rw [hB]
        _ = -(Ring.inverse x * ev (b * d e)) :=
              neg_mul (Ring.inverse x) (ev (b * d e))
        _ = -(ev (b * d e) * Ring.inverse x) := by
              rw [(hx_inv_central (ev (b * d e))).eq]
        _ = (-(ev (b * d e))) * Ring.inverse x :=
              (neg_mul (ev (b * d e)) (Ring.inverse x)).symm
        _ = ev (-(b * d e)) * Ring.inverse x := by rw [map_neg]
    calc -(Ring.inverse x) * (ev b * lam ^ e)
        = -(Ring.inverse x) * (ev b * (Q e * x + nz ^ e)) := by rw [hQ e]
      _ = -(Ring.inverse x) * ((ev b * (Q e * x)) + (ev b * nz ^ e)) := by
            rw [mul_add (ev b) (Q e * x) (nz ^ e)]
      _ = -(Ring.inverse x) * (ev b * (Q e * x)) +
            -(Ring.inverse x) * (ev b * nz ^ e) := by
            rw [mul_add (-(Ring.inverse x)) (ev b * (Q e * x)) (ev b * nz ^ e)]
      _ = -(ev b * Q e) + ev (-(b * d e)) * Ring.inverse x := by
            rw [hfirst, hsecond]
      _ = (∑ i ∈ Finset.range e, ev (-(b * d (e - 1 - i))) * lam ^ i) +
            ev (-(b * d e)) * Ring.inverse x := by rw [hnegQ]
  have hp_div : -(Ring.inverse x) * (p.sum (fun e b => ev b * lam ^ e)) =
      p'.sum (fun i b => ev b * lam ^ i) + ev (-polyResidue) * Ring.inverse x := by
    rw [Polynomial.sum_def, Finset.mul_sum]
    have hcongr : (∑ e ∈ p.support, -(Ring.inverse x) * (ev (p.coeff e) * lam ^ e)) =
        ∑ e ∈ p.support,
          ((∑ i ∈ Finset.range e, ev (-(p.coeff e * d (e - 1 - i))) * lam ^ i) +
            ev (-(p.coeff e * d e)) * Ring.inverse x) := by
      apply Finset.sum_congr rfl
      intro e _
      exact hterm e (p.coeff e)
    rw [hcongr, Finset.sum_add_distrib]
    have hp'_eq : p'.sum (fun i b => ev b * lam ^ i) =
        ∑ e ∈ p.support, ∑ i ∈ Finset.range e,
          ev (-(p.coeff e * d (e - 1 - i))) * lam ^ i := by
      simpa only [monoTerm] using hp'_sum
    have hres_eq : (∑ e ∈ p.support, ev (-(p.coeff e * d e))) * Ring.inverse x =
        ev (-polyResidue) * Ring.inverse x := by
      congr 1
      dsimp only [polyResidue]
      rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro e _
      rw [map_neg]
    rw [← hp'_eq, ← hres_eq, Finset.sum_mul]
  have hcentral_den : ∀ (j : ℕ+) (y : L), Commute (den j) y := by
    intro j y
    dsimp only [den]
    exact hcentral_lin (j : ℕ) y
  have hden_xu : ∀ (j : ℕ+) (hj : j ∈ c.support),
      den j = x + ((((n : ℕ) - (j : ℕ) : ℕ) : ℂ) • zl) := by
    intro j hj
    have hle : (j : ℕ) ≤ n := by have := hsupp j hj; omega
    dsimp only [den, x, lam, zl]
    rw [Nat.cast_sub hle]
    have hsub : (((n : ℕ) : ℂ) - ((j : ℕ) : ℂ)) • localizedZ F =
        ((n : ℕ) : ℂ) • localizedZ F - ((j : ℕ) : ℂ) • localizedZ F := by
      rw [Algebra.smul_def (R := ℂ) (A := LocalizedBorelLoopCohomology F ℂ),
        Algebra.smul_def (R := ℂ) (A := LocalizedBorelLoopCohomology F ℂ),
        Algebra.smul_def (R := ℂ) (A := LocalizedBorelLoopCohomology F ℂ),
        map_sub, sub_mul]
    rw [hsub]
    abel
  have hcentral_den_inv : ∀ (j : ℕ+) (hj : j ∈ c.support) (y : L),
      Commute (Ring.inverse (den j)) y := by
    intro j hj y
    exact hcomm_inv (hcentral_den j y) (hunit j hj)
  have htermPole : ∀ (j : ℕ+) (hj : j ∈ c.support) (b : LP),
      -(Ring.inverse x) * (ev b * Ring.inverse (den j)) =
        ev (b * dInv j) * Ring.inverse (den j) -
          ev (b * dInv j) * Ring.inverse x := by
    intro j hj b
    let uj : L := (((n : ℕ) - (j : ℕ) : ℕ) : ℂ) • zl
    let w : L := ev (dInv j)
    have hdj : den j = x + uj := hden_xu j hj
    have hju : (j : ℕ) < n := by have := hsupp j hj; omega
    have hdj_unit : IsUnit (den j) := hunit j hj
    have hwcentral : ∀ y : L, Commute w y := by
      intro y; dsimp only [w]; exact hcentral_evdInv j y
    have hwu : w * uj = 1 := by
      dsimp only [w, uj]
      exact hdInv_mul j hju
    have hwdj_minus : w * den j - w * x = 1 := by
      have h1 : w * (den j - x) = 1 := by
        rw [hdj]
        have hsub : x + uj - x = uj := by abel
        rw [hsub]
        exact hwu
      rw [mul_sub w (den j) x] at h1
      exact h1
    have hwrel : w - (w * den j) * Ring.inverse x = - Ring.inverse x := by
      have h1 : (w * den j - w * x) * Ring.inverse x = Ring.inverse x := by
        rw [hwdj_minus, one_mul]
      rw [sub_mul] at h1
      have hwx : (w * x) * Ring.inverse x = w := by
        rw [mul_assoc, Ring.mul_inverse_cancel x hx_unit, mul_one]
      rw [hwx] at h1
      calc w - (w * den j) * Ring.inverse x
          = -((w * den j) * Ring.inverse x - w) := (neg_sub _ _).symm
        _ = -Ring.inverse x := by rw [h1]
    have hA_dj : (-(Ring.inverse x) * Ring.inverse (den j)) * den j =
        -Ring.inverse x := by
      rw [mul_assoc, Ring.inverse_mul_cancel (den j) hdj_unit, mul_one]
    have hB_dj : (w * Ring.inverse (den j) - w * Ring.inverse x) * den j =
        -Ring.inverse x := by
      rw [sub_mul]
      have e1 : (w * Ring.inverse (den j)) * den j = w := by
        rw [mul_assoc, Ring.inverse_mul_cancel (den j) hdj_unit, mul_one]
      have e2 : (w * Ring.inverse x) * den j = (w * den j) * Ring.inverse x := by
        calc (w * Ring.inverse x) * den j
            = w * (Ring.inverse x * den j) := mul_assoc _ _ _
          _ = w * (den j * Ring.inverse x) := by
                rw [← (hcentral_den j (Ring.inverse x)).eq]
          _ = (w * den j) * Ring.inverse x := (mul_assoc _ _ _).symm
      rw [e1, e2, hwrel]
    have hfrac : -(Ring.inverse x) * Ring.inverse (den j) =
        w * Ring.inverse (den j) - w * Ring.inverse x := by
      have hfinal : ∀ A B : L, A * den j = B * den j → A = B := by
        intro A B hAB
        calc A = (A * den j) * Ring.inverse (den j) := by
              rw [mul_assoc, Ring.mul_inverse_cancel (den j) hdj_unit, mul_one]
          _ = (B * den j) * Ring.inverse (den j) := by rw [hAB]
          _ = B := by
              rw [mul_assoc, Ring.mul_inverse_cancel (den j) hdj_unit, mul_one]
      exact hfinal _ _ (hA_dj.trans hB_dj.symm)
    have hL : -(Ring.inverse x) * (ev b * Ring.inverse (den j)) =
        ev b * (-(Ring.inverse x) * Ring.inverse (den j)) := by
      calc -(Ring.inverse x) * (ev b * Ring.inverse (den j))
          = -(Ring.inverse x * (ev b * Ring.inverse (den j))) :=
              neg_mul (Ring.inverse x) (ev b * Ring.inverse (den j))
        _ = -(((Ring.inverse x * ev b) * Ring.inverse (den j))) := by
              rw [← mul_assoc (Ring.inverse x) (ev b) (Ring.inverse (den j))]
        _ = -(((ev b * Ring.inverse x) * Ring.inverse (den j))) := by
              rw [(hx_inv_central (ev b)).eq]
        _ = -(ev b * (Ring.inverse x * Ring.inverse (den j))) := by
              rw [mul_assoc (ev b) (Ring.inverse x) (Ring.inverse (den j))]
        _ = ev b * (-(Ring.inverse x * Ring.inverse (den j))) :=
              (mul_neg (ev b) (Ring.inverse x * Ring.inverse (den j))).symm
        _ = ev b * (-(Ring.inverse x) * Ring.inverse (den j)) := by
              rw [(neg_mul (Ring.inverse x) (Ring.inverse (den j))).symm]
    have hbw : ev b * w = ev (b * dInv j) := by
      dsimp only [w]
      rw [← map_mul]
    calc -(Ring.inverse x) * (ev b * Ring.inverse (den j))
        = ev b * (-(Ring.inverse x) * Ring.inverse (den j)) := hL
      _ = ev b * (w * Ring.inverse (den j) - w * Ring.inverse x) := by rw [hfrac]
      _ = ev b * (w * Ring.inverse (den j)) - ev b * (w * Ring.inverse x) := by
            rw [mul_sub]
      _ = (ev b * w) * Ring.inverse (den j) -
            (ev b * w) * Ring.inverse x := by
            rw [← mul_assoc (ev b) w (Ring.inverse (den j)),
              ← mul_assoc (ev b) w (Ring.inverse x)]
      _ = ev (b * dInv j) * Ring.inverse (den j) -
            ev (b * dInv j) * Ring.inverse x := by rw [hbw]
  have hc_div : -(Ring.inverse x) * (c.sum (fun j b => ev b * Ring.inverse (den j))) =
      cModified.sum (fun j b => ev b * Ring.inverse (den j)) -
        ev (poleResidue) * Ring.inverse x := by
    rw [Finsupp.sum, Finset.mul_sum]
    have hcongr : (∑ j ∈ c.support,
          -(Ring.inverse x) * (ev (c j) * Ring.inverse (den j))) =
        ∑ j ∈ c.support,
          (ev (c j * dInv j) * Ring.inverse (den j) -
            ev (c j * dInv j) * Ring.inverse x) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact htermPole j hj (c j)
    rw [hcongr, Finset.sum_sub_distrib]
    congr 1
    · dsimp only [cModified]
      rw [Finsupp.sum_onFinset c.support (fun j => c j * dInv j) _
        (fun j b => ev b * Ring.inverse (den j)) (fun i _ => by simp)]
    · -- sum of residue terms equals ev poleResidue * invx
      dsimp only [poleResidue]
      rw [map_sum, Finset.sum_mul]
  have hc'_sum : c'.sum (fun j b => ev b * Ring.inverse (den j)) =
      cModified.sum (fun j b => ev b * Ring.inverse (den j)) +
        ev nCoeff * Ring.inverse x := by
    dsimp only [c']
    rw [Finsupp.sum_add_index' (fun j => by simp) (fun j b c => by simp [add_mul])]
    congr 1
    rw [Finsupp.sum_single_index
      (h := fun j b => ev b * Ring.inverse (den j)) (by simp)]
    congr 1
  have hfinal_eq : -(Ring.inverse x) * v =
      p'.sum (fun i b => ev b * lam ^ i) +
        c'.sum (fun j b => ev b * Ring.inverse (den j)) := by
    rw [hv_eq, mul_add, hp_div, hc_div, hc'_sum]
    have hres : ev (-polyResidue) * Ring.inverse x -
        ev poleResidue * Ring.inverse x = ev nCoeff * Ring.inverse x := by
      dsimp only [nCoeff]
      have h1 : ev (-(polyResidue + poleResidue)) =
          - ev polyResidue - ev poleResidue := by
        rw [map_neg, map_add]
        abel
      have hnegp : ev (-polyResidue) = - ev polyResidue := map_neg ev polyResidue
      rw [h1, hnegp, sub_mul]
    have hrearr :
        (p'.sum (fun i b => ev b * lam ^ i) + ev (-polyResidue) * Ring.inverse x) +
          (cModified.sum (fun j b => ev b * Ring.inverse (den j)) -
            ev poleResidue * Ring.inverse x) =
        p'.sum (fun i b => ev b * lam ^ i) +
          (cModified.sum (fun j b => ev b * Ring.inverse (den j)) +
            (ev (-polyResidue) * Ring.inverse x - ev poleResidue * Ring.inverse x)) := by
      abel
    rw [hrearr, hres]
  refine ⟨p', c', ?_, hsupp_c'⟩
  rw [fixedDivisorBorelPartialFractionPresentation_def F]
  refine ⟨hc'_unit, ?_⟩
  simpa only [den] using hfinal_eq

end HodgeAtoms
