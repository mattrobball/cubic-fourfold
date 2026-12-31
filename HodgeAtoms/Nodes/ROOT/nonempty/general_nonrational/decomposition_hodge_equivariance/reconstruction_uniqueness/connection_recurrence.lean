module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Data.Matrix.Mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.normalized_factorization.support_uniqueness.loop_support_matrix_mul

public noncomputable section

open TauCeti
open scoped Classical BigOperators

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- A matrix over the loop ring satisfying the inhomogeneous upward-shift connection recurrence
with a zero-origin potential has no positive loop powers, has identity loop-zero slice, and its
minus-one slice is the zero-loop slice of the potential, away from curve and bulk degree zero. -/
theorem connectionRecurrence_support
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (A C : Matrix K K (𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))))
    (cupMat : Matrix K K ℂ)
    (degD : D → ℂ)
    (hdeg : ∀ (d : D) (m : K →₀ ℕ), (d ≠ 0 ∨ m ≠ 0) →
      degD d + ((Finsupp.degree m : ℕ) : ℂ) ≠ 0)
    (hAorig : A.map (fun a =>
      TauCeti.NovikovSeries.single (N := e) (0 : D)
        (TauCeti.SuperMvPowerSeries.C p
          (AlgHom.id (LaurentSeries (LaurentPolynomial ℂ))
            (LaurentSeries (LaurentPolynomial ℂ)))
          ((a.coeff 0).coeff 0))) = 1)
    (hC0 : ∀ i j, ((C i j).coeff 0).coeff 0 = 0)
    (hCz0 : ∀ i j d m k z, z ≠ 0 → (((((C i j).coeff d).coeff m).coeff k).coeff z) = 0)
    (hrec :
      let R := 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))
      let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
      let cup : Matrix K K R := Matrix.of fun i j => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (cupMat i j))))
      ∀ (i j : K) (d : D) (m : K →₀ ℕ) (k z : ℤ),
        (degD d + ((Finsupp.degree m : ℕ) : ℂ)) * coef (A i j) d m k z =
          coef ((A * (cup + C) - cup * A) i j) d m k (z + 1)) :
    let R := 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))
    let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
    (∀ i j d m k z, 0 < z → coef (A i j) d m k z = 0) ∧
    (∀ i j d m k, coef (A i j) d m k 0 =
      coef ((1 : Matrix K K R) i j) d m k 0) ∧
    (∀ i j d m k, (d ≠ 0 ∨ m ≠ 0) →
      (degD d + ((Finsupp.degree m : ℕ) : ℂ)) * coef (A i j) d m k (-1) =
        coef (C i j) d m k 0) := by
  classical
  let Ac := LaurentSeries (LaurentPolynomial ℂ)
  let R := 𝒮(p, e, Ac)
  let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
  let cup : Matrix K K R := Matrix.of fun i j => TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (cupMat i j))))
  let below (d : D) : Finset D := (hfin (e d)).toFinset
  have hbelow_mem : ∀ (d x : D), x ∈ below d ↔ e x < e d := by
    intro d x
    simp only [below, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have hcard_lt : ∀ d1 d2 : D, e d1 < e d2 → (below d1).card < (below d2).card := by
    intro d1 d2 h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    constructor
    · intro x hx
      rw [hbelow_mem d1 x] at hx
      rw [hbelow_mem d2 x]
      linarith
    · intro heq
      have hmem : d1 ∈ below d2 := (hbelow_mem d2 d1).mpr h
      rw [← heq] at hmem
      have hlt : e d1 < e d1 := (hbelow_mem d1 d1).mp hmem
      exact (lt_irrefl _ hlt)
  have hsum_coeff {ι : Type} (s : Finset ι) (g : ι → Ac) (k z : ℤ) :
      ((∑ l ∈ s, g l).coeff k).coeff z = ∑ l ∈ s, ((g l).coeff k).coeff z := by
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, HahnSeries.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  have hsum_univ (g : K → Ac) (k z : ℤ) :
      ((∑ l : K, g l).coeff k).coeff z = ∑ l : K, ((g l).coeff k).coeff z := by
    simpa using hsum_coeff Finset.univ g k z
  have hlp_sum (s : Finset (ℤ × ℤ)) (g : ℤ × ℤ → LaurentPolynomial ℂ) (z : ℤ) :
      (∑ x ∈ s, g x).coeff z = ∑ x ∈ s, (g x).coeff z := by
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, ih]
  have hsuper_sum : ∀ {ι : Type} (s : Finset ι)
      (g : ι → TauCeti.SuperMvPowerSeries p (AlgHom.id Ac Ac)) (m : K →₀ ℕ),
      ((∑ l ∈ s, g l).coeff m) = ∑ l ∈ s, (g l).coeff m := by
    intro ι s g m
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, SuperMvPowerSeries.coeff_add, ih]
  have hcoef_sub : ∀ (a b : R) (d : D) (m : K →₀ ℕ) (k z : ℤ),
      coef (a - b) d m k z = coef a d m k z - coef b d m k z := by
    intro a b d m k z
    simp only [coef]
    rw [NovikovSeries.coeff_sub, SuperMvPowerSeries.coeff_sub,
      HahnSeries.coeff_sub, AddMonoidAlgebra.coeff_sub_apply]
  have hcoef_add : ∀ (a b : R) (d : D) (m : K →₀ ℕ) (k z : ℤ),
      coef (a + b) d m k z = coef a d m k z + coef b d m k z := by
    intro a b d m k z
    simp only [coef]
    rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
      HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  have hC_zero (v : Ac) (c : ℂ) (k z : ℤ) (hv : (v.coeff k).coeff z = 0) :
      ((HahnSeries.C (LaurentPolynomial.C c) * v).coeff k).coeff z = 0 := by
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul,
      LaurentPolynomial.coeff_C_mul, hv, mul_zero]
  have hC_zero_right (v : Ac) (c : ℂ) (k z : ℤ) (hv : (v.coeff k).coeff z = 0) :
      ((v * (HahnSeries.C (LaurentPolynomial.C c) : Ac)).coeff k).coeff z = 0 := by
    rw [HahnSeries.C_apply, HahnSeries.coeff_mul_single_zero, mul_comm,
      LaurentPolynomial.coeff_C_mul, hv, mul_zero]
  have hsmul_coeff_zero (u : ℤˣ) (w : Ac) (k z : ℤ)
      (hw : (w.coeff k).coeff z = 0) :
      ((u • w).coeff k).coeff z = 0 := by
    rcases Int.units_eq_one_or u with rfl | rfl
    · simpa using hw
    · rw [Units.smul_def]
      have hneg : (((-1 : ℤˣ) : ℤ) • w) = -w := by
        rw [show ((-1 : ℤˣ) : ℤ) = (-1 : ℤ) by rfl]
        simp
      rw [hneg, HahnSeries.coeff_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hw,
        neg_zero]
  have hAc_mul_zero (X Y : Ac) (z0 : ℤ)
      (hY : ∀ k z, z ≠ 0 → (Y.coeff k).coeff z = 0)
      (hX : ∀ k, (X.coeff k).coeff z0 = 0) (k0 : ℤ) :
      ((X * Y).coeff k0).coeff z0 = 0 := by
    rw [HahnSeries.coeff_mul, hlp_sum]
    refine Finset.sum_eq_zero fun ij _ => ?_
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun m1 hm1 => ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun m2 hm2 => ?_
    by_cases hsum : m1 + m2 = z0
    · rw [if_pos hsum]
      have hm2zero : m2 = 0 := by
        by_contra hne
        have hnz : (Y.coeff ij.2).coeff m2 ≠ 0 := Finsupp.mem_support_iff.mp hm2
        exact hnz (hY ij.2 m2 hne)
      subst hm2zero
      have hm1z : m1 = z0 := by omega
      subst hm1z
      rw [hX (ij.1), zero_mul]
    · rw [if_neg hsum]
  have hcup_orig : cup.map (fun a => TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))) = cup := by
    ext i j : 2
    simp only [Matrix.map_apply, Matrix.of_apply, cup]
    rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_zero_C]
  have hcup_entry (a b : K) :
      ((cup a b).coeff 0).coeff 0 =
        HahnSeries.C (LaurentPolynomial.C (cupMat a b)) := by
    simp only [Matrix.of_apply, cup]
    rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_zero_C]
  have hcup_z0 : ∀ i j d m k z, z ≠ 0 → coef (cup i j) d m k z = 0 := by
    intro i j d m k z hz
    simp only [Matrix.of_apply, cup, coef]
    by_cases hd : d = 0
    · subst hd
      rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_C]
      by_cases hm : m = 0
      · subst hm
        rw [if_pos rfl, HahnSeries.C_apply]
        by_cases hk : k = 0
        · subst hk
          rw [HahnSeries.coeff_single_same, LaurentPolynomial.C_apply]
          simp [hz]
        · rw [HahnSeries.coeff_single_of_ne hk]
          simp
      · rw [if_neg hm, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero,
        HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hA0 (i j : K) : ((A i j).coeff 0).coeff 0 = (((1 : Matrix K K R) i j).coeff 0).coeff 0 := by
    have h := congrFun (congrFun hAorig i) j
    rw [Matrix.map_apply] at h
    have hc := congrArg (fun x : R => ((x.coeff 0).coeff 0)) h
    have horig : (((TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (((A i j).coeff 0).coeff 0))) : R).coeff 0).coeff 0 =
        ((A i j).coeff 0).coeff 0 := by
      rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_C]
      simp
    -- hc has horig on the left
    rwa [horig] at hc
  have hone_entry (i j : K) (d : D) (m : K →₀ ℕ) (k z : ℤ) :
      coef ((1 : Matrix K K R) i j) d m k z =
        if i = j ∧ d = 0 ∧ m = 0 ∧ k = 0 ∧ z = 0 then 1 else 0 := by
    simp only [coef]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      by_cases hd : d = 0 <;> by_cases hm : m = 0 <;> by_cases hk : k = 0 <;>
        by_cases hz : z = 0 <;>
        simp [NovikovSeries.coeff_one, SuperMvPowerSeries.coeff_one,
          HahnSeries.coeff_one, LaurentPolynomial.coeff_one, hd, hm, hk, hz]
    · rw [Matrix.one_apply_ne hij]
      simp [coef, hij]
  have hneg_main : ∀ (n : ℕ) (d : D), (below d).card = n →
      ∀ (m : K →₀ ℕ), ∀ i j k z, 0 < z → coef (A i j) d m k z = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d hcard m
      have hinner : ∀ (r : ℕ), ∀ (m : K →₀ ℕ), Finsupp.degree m = r →
          ∀ i j k z, 0 < z → coef (A i j) d m k z = 0 := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ihr =>
          intro m hmdeg i j k z hz
          by_cases hdm : d = 0 ∧ m = 0
          · rcases hdm with ⟨rfl, rfl⟩
            have h := congrArg (fun x : Ac => (x.coeff k).coeff z) (hA0 i j)
            change coef (A i j) 0 0 k z = coef ((1 : Matrix K K R) i j) 0 0 k z at h
            rw [hone_entry i j 0 0 k z] at h
            rw [h]
            rw [if_neg]
            intro hc
            rcases hc with ⟨_, _, _, _, hz0⟩
            omega
          · have hdm' : d ≠ 0 ∨ m ≠ 0 := by
              by_contra hnot
              push Not at hnot
              exact hdm hnot
            have hsmall : ∀ (d1 : D) (m1 : K →₀ ℕ),
                (below d1).card < n ∨ (d1 = d ∧ Finsupp.degree m1 < r) →
                ∀ i j k z, 0 < z → coef (A i j) d1 m1 k z = 0 := by
              intro d1 m1 hlt i j k z hz
              rcases hlt with hlt | ⟨hd1, hlt⟩
              · exact ih (below d1).card hlt d1 rfl m1 i j k z hz
              · subst hd1
                exact ihr (Finsupp.degree m1) hlt m1 rfl i j k z hz
            have hstep : ∀ (k z : ℤ), 0 < z →
                (∀ i j, coef (A i j) d m k (z + 1) = 0) →
                ∀ i j, coef (A i j) d m k z = 0 := by
              intro k z hzpos hnext i j
              have hAC : coef ((A * C) i j) d m k (z + 1) = 0 := by
                change ((((((A * C) i j).coeff d).coeff m).coeff k).coeff (z + 1)) = 0
                rw [Matrix.mul_apply, NovikovSeries.coeff_sum, hsuper_sum, hsum_univ]
                apply Finset.sum_eq_zero
                intro l _
                rw [NovikovSeries.coeff_mul (A i l) (C l j) d, hsuper_sum, hsum_coeff]
                apply Finset.sum_eq_zero
                intro pr hpr
                have hd : pr.1 + pr.2 = d :=
                  ((Set.Finite.mem_toFinset _).mp hpr).1
                by_cases hm : OddSquarefree p m
                · rw [SuperMvPowerSeries.coeff_mul ((A i l).coeff pr.1)
                    ((C l j).coeff pr.2) hm, hsum_coeff]
                  apply Finset.sum_eq_zero
                  intro qr hqr
                  have hq : qr.1 + qr.2 = m :=
                    Finset.HasAntidiagonal.mem_antidiagonal.mp hqr
                  have hpow : (AlgHom.id Ac Ac) ^ oddDegree p qr.1 = AlgHom.id Ac Ac :=
                    one_pow _
                  rw [hpow, AlgHom.id_apply]
                  by_cases hCz : (((C l j).coeff pr.2).coeff qr.2) = 0
                  · rw [hCz, mul_zero, smul_zero]
                    simp
                  · have hne : pr.2 ≠ 0 ∨ qr.2 ≠ 0 := by
                      by_contra hnot
                      push Not at hnot
                      rcases hnot with ⟨hp2, hq2⟩
                      rw [hp2, hq2] at hCz
                      exact hCz (hC0 l j)
                    have hsmallcase : (below pr.1).card < n ∨
                        (pr.1 = d ∧ Finsupp.degree qr.1 < r) := by
                      by_cases hp2 : pr.2 = 0
                      · right
                        constructor
                        · rw [hp2, add_zero] at hd
                          exact hd
                        · have hq2 : qr.2 ≠ 0 := by
                            intro hq2
                            rw [hp2, hq2] at hCz
                            exact hCz (hC0 l j)
                          have hdegq2 : Finsupp.degree qr.2 ≠ 0 := fun h0 =>
                            hq2 ((Finsupp.degree_eq_zero_iff qr.2).mp h0)
                          have hpos : 0 < Finsupp.degree qr.2 :=
                            Nat.pos_of_ne_zero hdegq2
                          have hsumdeg : Finsupp.degree qr.1 + Finsupp.degree qr.2 =
                              Finsupp.degree m := by
                            have h := congrArg (fun x : K →₀ ℕ => Finsupp.degree x) hq
                            rw [map_add] at h
                            exact h
                          have hlt : Finsupp.degree qr.1 < Finsupp.degree m := by
                            omega
                          rwa [hmdeg] at hlt
                      · left
                        have hpos : 0 < e pr.2 := hp pr.2 hp2
                        have hesum : e pr.1 + e pr.2 = e d := by
                          have h := congrArg e hd
                          rw [map_add] at h
                          exact h
                        have helt : e pr.1 < e d := by linarith
                        have hlt := hcard_lt pr.1 d helt
                        rwa [hcard] at hlt
                    have hXz : ∀ k1,
                        ((((A i l).coeff pr.1).coeff qr.1).coeff k1).coeff (z + 1) = 0 := by
                      intro k1
                      exact hsmall pr.1 qr.1 hsmallcase i l k1 (z + 1) (by omega)
                    have hYz : ∀ k2 z2, z2 ≠ 0 →
                        ((((C l j).coeff pr.2).coeff qr.2).coeff k2).coeff z2 = 0 := by
                      intro k2 z2 hz2
                      exact hCz0 l j pr.2 qr.2 k2 z2 hz2
                    have hprod0 :
                        (((((A i l).coeff pr.1).coeff qr.1) *
                          (((C l j).coeff pr.2).coeff qr.2)).coeff k).coeff (z + 1) = 0 :=
                      hAc_mul_zero _ _ (z + 1) hYz hXz k
                    exact hsmul_coeff_zero
                      ((-1 : ℤˣ) ^ koszulExponent p qr.1 qr.2)
                      ((((A i l).coeff pr.1).coeff qr.1) *
                        (((C l j).coeff pr.2).coeff qr.2)) k (z + 1) hprod0
                · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm]
                  simp
              have hleft : coef ((A * cup - cup * A) i j) d m k (z + 1) = 0 := by
                simp only [coef]
                rw [Matrix.sub_apply, NovikovSeries.coeff_sub,
                  SuperMvPowerSeries.coeff_sub, HahnSeries.coeff_sub,
                  AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero]
                have hL : ((((((A * cup) i j).coeff d).coeff m).coeff k).coeff
                    (z + 1)) = 0 := by
                  rw [(const_matrix_mul_coeff p e cup A hcup_orig i j d m).2, hsum_coeff]
                  refine Finset.sum_eq_zero fun l _ => ?_
                  rw [hcup_entry l j, mul_comm]
                  exact hC_zero _ (cupMat l j) k (z + 1) (hnext i l)
                have hR : ((((((cup * A) i j).coeff d).coeff m).coeff k).coeff
                    (z + 1)) = 0 := by
                  rw [(const_matrix_mul_coeff p e cup A hcup_orig i j d m).1, hsum_coeff]
                  refine Finset.sum_eq_zero fun l _ => ?_
                  rw [hcup_entry i l]
                  exact hC_zero _ (cupMat i l) k (z + 1) (hnext l j)
                rw [hL, hR]
              have hcomm0 : coef ((A * (cup + C) - cup * A) i j) d m k (z + 1) = 0 := by
                have hsplit : A * (cup + C) - cup * A =
                    (A * cup - cup * A) + A * C := by
                  rw [Matrix.mul_add]
                  abel
                rw [hsplit, Matrix.add_apply, hcoef_add, hleft, hAC, add_zero]
              have hmul := hrec i j d m k z
              change (degD d + ((Finsupp.degree m : ℕ) : ℂ)) *
                  coef (A i j) d m k z =
                coef ((A * (cup + C) - cup * A) i j) d m k (z + 1) at hmul
              rw [hcomm0] at hmul
              exact (mul_eq_zero.mp hmul).resolve_left (hdeg d m hdm')
            have hvanish : ∀ (k z : ℤ) (i j : K), 0 < z → coef (A i j) d m k z = 0 := by
              intro k z i j hz
              let Ssupp : Finset ℤ :=
                (Finset.univ : Finset (K × K)).biUnion fun ij =>
                  ((((A ij.1 ij.2).coeff d).coeff m).coeff k).coeff.support
              by_contra hc
              have hmem : z ∈ Ssupp := Finset.mem_biUnion.mpr
                ⟨(i, j), Finset.mem_univ _, Finsupp.mem_support_iff.mpr hc⟩
              have hnon : Ssupp.Nonempty := ⟨z, hmem⟩
              let zmax : ℤ := Ssupp.max' hnon
              have hzpos : 0 < zmax :=
                lt_of_lt_of_le hz (Finset.le_max' Ssupp z hmem)
              have hnext : ∀ i j, coef (A i j) d m k (zmax + 1) = 0 := by
                intro i j
                by_contra hc'
                have hmem' : zmax + 1 ∈ Ssupp := Finset.mem_biUnion.mpr
                  ⟨(i, j), Finset.mem_univ _, Finsupp.mem_support_iff.mpr hc'⟩
                have hle : zmax + 1 ≤ zmax := Finset.le_max' Ssupp (zmax + 1) hmem'
                omega
              have hall0 := hstep k zmax hzpos hnext
              obtain ⟨ij, -, hij⟩ := Finset.mem_biUnion.mp (Finset.max'_mem Ssupp hnon)
              exact (Finsupp.mem_support_iff.mp hij) (hall0 ij.1 ij.2)
            exact hvanish k z i j hz
      intro i j
      exact hinner (Finsupp.degree m) m rfl i j
  have hneg : ∀ i j d m k z, 0 < z → coef (A i j) d m k z = 0 :=
    fun i j d m k z hz => hneg_main (below d).card d rfl m i j k z hz
  have hCtot_z : ∀ i j d m k z, z ≠ 0 → coef ((cup + C) i j) d m k z = 0 := by
    intro i j d m k z hz
    simp only [coef]
    rw [Matrix.add_apply, NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
      HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    change coef (cup i j) d m k z + coef (C i j) d m k z = 0
    have hcu : coef (cup i j) d m k z = 0 := hcup_z0 i j d m k z hz
    have hcc : coef (C i j) d m k z = 0 := hCz0 i j d m k z hz
    rw [hcu, hcc, add_zero]
  have hnorm : ∀ i j d m k, coef (A i j) d m k 0 =
      coef ((1 : Matrix K K R) i j) d m k 0 := by
    intro i j d m k
    by_cases hdm : d = 0 ∧ m = 0
    · rcases hdm with ⟨rfl, rfl⟩
      have h := congrArg (fun x : Ac => (x.coeff k).coeff 0) (hA0 i j)
      simpa only [coef] using h
    · have hdm' : d ≠ 0 ∨ m ≠ 0 := by
        by_contra hnot
        push Not at hnot
        exact hdm hnot
      have hone0 : coef ((1 : Matrix K K R) i j) d m k 0 = 0 := by
        rw [hone_entry i j d m k 0, if_neg]
        rintro ⟨_, hd, hm, _⟩
        exact hdm ⟨hd, hm⟩
      rw [hone0]
      by_contra hne
      have hrec0 := hrec i j d m k 0
      change (degD d + ((Finsupp.degree m : ℕ) : ℂ)) *
          coef (A i j) d m k 0 =
        coef ((A * (cup + C) - cup * A) i j) d m k (0 + 1) at hrec0
      rw [zero_add] at hrec0
      have hRzero : coef ((A * (cup + C) - cup * A) i j) d m k 1 = 0 := by
        have hA1 : ∀ i j d m k, coef (A i j) d m k 1 = 0 := fun i j d m k => hneg i j d m k 1 (by norm_num)
        have hcupC1 : ∀ i j d m k, coef ((cup + C) i j) d m k 1 = 0 := by
          intro i j d m k
          dsimp only [coef]
          rw [Matrix.add_apply, NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
            HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          change coef (cup i j) d m k 1 + coef (C i j) d m k 1 = 0
          have hcu : coef (cup i j) d m k 1 = 0 := hcup_z0 i j d m k 1 (by norm_num)
          have hcc : coef (C i j) d m k 1 = 0 := hCz0 i j d m k 1 (by norm_num)
          rw [hcu, hcc, add_zero]
        have hup : ∀ i j, coef ((A * (cup + C)) i j) d m k 1 = 0 := by
          intro i j
          exact loopSupport_matrix_mul p e (P := fun z => z ≠ 1) (Q := fun z => z = 0)
            (R := fun z => z ≠ 1) (by intro a b ha hb; subst hb; simpa using ha)
            A (cup + C)
            (fun i j d n a z hz => by
              have hz1 : z = 1 := by simpa using hz
              subst hz1
              exact hA1 i j d n a)
            (fun i j d n a z hz => by
              have hz0 : z ≠ 0 := by simpa using hz
              exact hCtot_z i j d n a z hz0) i j d m k 1 (by norm_num)
        have hleft : ∀ i j, coef ((cup * A) i j) d m k 1 = 0 := by
          intro i j
          exact loopSupport_matrix_mul p e (P := fun z => z = 0) (Q := fun z => z ≠ 1)
            (R := fun z => z ≠ 1) (by intro a b ha hb; subst ha; simpa using hb)
            cup A
            (fun i j d n a z hz => by
              have hz0 : z ≠ 0 := by simpa using hz
              exact hcup_z0 i j d n a z hz0)
            (fun i j d n a z hz => by
              have hz1 : z = 1 := by simpa using hz
              subst hz1
              exact hA1 i j d n a) i j d m k 1 (by norm_num)
        have hsub : coef ((A * (cup + C) - cup * A) i j) d m k 1 =
            coef ((A * (cup + C)) i j) d m k 1 - coef ((cup * A) i j) d m k 1 := by
          exact hcoef_sub _ _ d m k 1
        rw [hsub, hup i j, hleft i j, sub_zero]
      rw [hRzero] at hrec0
      exact hne ((mul_eq_zero.mp hrec0).resolve_left (hdeg d m hdm'))
  refine ⟨hneg, hnorm, ?_⟩
  intro i j d m k hdm
  let E : Matrix K K R := A - 1
  have hE0 : ∀ i j d m k, coef (E i j) d m k 0 = 0 := by
    intro i j d m k
    dsimp only [E, Matrix.sub_apply]
    rw [hcoef_sub (A i j) ((1 : Matrix K K R) i j) d m k 0, hnorm i j d m k, sub_self]
  -- use the minus-one recurrence directly
  have hrec' := hrec i j d m k (-1)
  change (degD d + ((Finsupp.degree m : ℕ) : ℂ)) * coef (A i j) d m k (-1) =
    coef ((A * (cup + C) - cup * A) i j) d m k (-1 + 1) at hrec'
  have h1 : ((-1 : ℤ) + 1) = 0 := by norm_num
  rw [h1] at hrec'
  -- the z=0 slice of A - 1 vanishes, and cup and C have z-support zero
  have hE_C : ∀ i j, coef ((E * (cup + C)) i j) d m k 0 = 0 := by
    intro i j
    exact loopSupport_matrix_mul p e (P := fun z => z ≠ 0) (Q := fun z => z = 0)
      (R := fun z => z ≠ 0) (by intro a b ha hb; subst hb; simpa using ha)
      E (cup + C)
      (fun i j d n a z hz => by
        have hz0 : z = 0 := by simpa using hz
        subst hz0
        exact hE0 i j d n a)
      (fun i j d n a z hz => by
        have hz0 : z ≠ 0 := by simpa using hz
        exact hCtot_z i j d n a z hz0) i j d m k 0 (by decide)
  have hcup_E : ∀ i j, coef ((cup * E) i j) d m k 0 = 0 := by
    intro i j
    exact loopSupport_matrix_mul p e (P := fun z => z = 0) (Q := fun z => z ≠ 0)
      (R := fun z => z ≠ 0) (by intro a b ha hb; subst ha; simpa using hb)
      cup E
      (fun i j d n a z hz => by
        have hz0 : z ≠ 0 := by simpa using hz
        exact hcup_z0 i j d n a z hz0)
      (fun i j d n a z hz => by
        have hz0 : z = 0 := by simpa using hz
        subst hz0
        exact hE0 i j d n a) i j d m k 0 (by decide)
  have hsplitEq : A * (cup + C) - cup * A - C = E * (cup + C) - cup * E := by
    dsimp only [E]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  have hcoefEq : coef ((A * (cup + C) - cup * A) i j) d m k 0 =
      coef (C i j) d m k 0 := by
    have h := congrArg (fun M : Matrix K K R => coef (M i j) d m k 0) hsplitEq
    rw [Matrix.sub_apply, hcoef_sub] at h
    have hrhs : coef ((E * (cup + C) - cup * E) i j) d m k 0 = 0 := by
      rw [Matrix.sub_apply, hcoef_sub, hE_C i j, hcup_E i j, sub_zero]
    rw [hrhs, sub_eq_zero] at h
    exact h
  rw [hcoefEq] at hrec'
  exact hrec'

end HodgeAtoms
