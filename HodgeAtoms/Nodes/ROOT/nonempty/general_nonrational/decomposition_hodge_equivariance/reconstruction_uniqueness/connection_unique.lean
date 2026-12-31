module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.HahnSeries.Multiplication
public import Mathlib.Data.Matrix.Mul

public noncomputable section

open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Two transition matrices whose connection coefficients differ by a matrix `C` vanishing at
the origin, and which agree at the origin, coincide if both satisfy the linear upward-shift
recurrence with nonvanishing scalar factor away from `(0, 0)`. -/
theorem connectionSolution_unique
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d ≤ c}.Finite)
    (A A' C : Matrix K K (𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))))
    (hA0 : ∀ i j, ((A i j).coeff 0).coeff 0 = ((A' i j).coeff 0).coeff 0)
    (hC0 : ∀ i j, ((C i j).coeff 0).coeff 0 = 0)
    (cupMat : Matrix K K ℂ)
    (degD : D → ℂ)
    (hdeg : ∀ (d : D) (m : K →₀ ℕ), (d ≠ 0 ∨ m ≠ 0) →
      degD d + ((Finsupp.degree m : ℕ) : ℂ) ≠ 0)
    (hrec :
      let R := 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))
      let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
      let cup : Matrix K K R := Matrix.of fun i j => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (cupMat i j))))
      ∀ (i j : K) (d : D) (m : K →₀ ℕ) (k z : ℤ),
        (degD d + ((Finsupp.degree m : ℕ) : ℂ)) * coef (A i j) d m k z =
          coef ((A * (cup + C) - cup * A) i j) d m k (z + 1))
    (hrec' :
      let R := 𝒮(p, e, LaurentSeries (LaurentPolynomial ℂ))
      let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
      let cup : Matrix K K R := Matrix.of fun i j => TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (cupMat i j))))
      ∀ (i j : K) (d : D) (m : K →₀ ℕ) (k z : ℤ),
        (degD d + ((Finsupp.degree m : ℕ) : ℂ)) * coef (A' i j) d m k z =
          coef ((A' * (cup + C) - cup * A') i j) d m k (z + 1)) :
    A = A' := by
  classical
  let Ac := LaurentSeries (LaurentPolynomial ℂ)
  let R := 𝒮(p, e, Ac)
  let coef (a : R) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
  let cup : Matrix K K R := Matrix.of fun i j => TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C (cupMat i j))))
  let E : Matrix K K R := A - A'
  let below (d : D) : Finset D := (hfin (e d)).toFinset.filter (fun x => e x < e d)
  have hbelow_mem : ∀ (d x : D), x ∈ below d ↔ e x < e d := by
    intro d x
    simp only [below, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun h => h.2, fun h => ⟨le_of_lt h, h⟩⟩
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
  have hsum_coeff (s : Finset K) (g : K → Ac) (k z : ℤ) :
      ((∑ l ∈ s, g l).coeff k).coeff z = ∑ l ∈ s, ((g l).coeff k).coeff z := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, HahnSeries.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]
  have hsuper_sum : ∀ {ι : Type} (s : Finset ι)
      (g : ι → TauCeti.SuperMvPowerSeries p (AlgHom.id Ac Ac)) (m : K →₀ ℕ),
      ((∑ l ∈ s, g l).coeff m) = ∑ l ∈ s, (g l).coeff m := by
    intro ι s g m
    classical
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
  have hrecE : ∀ (i j : K) (d : D) (m : K →₀ ℕ) (k z : ℤ),
      (degD d + ((Finsupp.degree m : ℕ) : ℂ)) * coef (E i j) d m k z =
        coef ((E * (cup + C) - cup * E) i j) d m k (z + 1) := by
    intro i j d m k z
    have hEcoef : coef (E i j) d m k z =
        coef (A i j) d m k z - coef (A' i j) d m k z := by
      simp only [E, Matrix.sub_apply, coef]
      rw [NovikovSeries.coeff_sub, SuperMvPowerSeries.coeff_sub,
        HahnSeries.coeff_sub, AddMonoidAlgebra.coeff_sub_apply]
    have hmat : (A * (cup + C) - cup * A) - (A' * (cup + C) - cup * A') =
        E * (cup + C) - cup * E := by
      simp only [E, Matrix.sub_mul, Matrix.mul_sub]
      abel
    have hcommdiff : coef ((A * (cup + C) - cup * A) i j) d m k (z + 1) -
        coef ((A' * (cup + C) - cup * A') i j) d m k (z + 1) =
        coef ((E * (cup + C) - cup * E) i j) d m k (z + 1) := by
      have h := congrArg (fun M : Matrix K K R => coef (M i j) d m k (z + 1)) hmat
      rw [Matrix.sub_apply] at h
      rw [hcoef_sub] at h
      exact h
    have hA := hrec i j d m k z
    have hA' := hrec' i j d m k z
    change (degD d + ((Finsupp.degree m : ℕ) : ℂ)) * coef (A i j) d m k z =
        coef ((A * (cup + C) - cup * A) i j) d m k (z + 1) at hA
    change (degD d + ((Finsupp.degree m : ℕ) : ℂ)) * coef (A' i j) d m k z =
        coef ((A' * (cup + C) - cup * A') i j) d m k (z + 1) at hA'
    calc
      (degD d + ((Finsupp.degree m : ℕ) : ℂ)) * coef (E i j) d m k z
          = (degD d + ((Finsupp.degree m : ℕ) : ℂ)) * coef (A i j) d m k z -
            (degD d + ((Finsupp.degree m : ℕ) : ℂ)) * coef (A' i j) d m k z := by
              rw [hEcoef, mul_sub]
      _ = coef ((A * (cup + C) - cup * A) i j) d m k (z + 1) -
            coef ((A' * (cup + C) - cup * A') i j) d m k (z + 1) := by
              rw [hA, hA']
      _ = coef ((E * (cup + C) - cup * E) i j) d m k (z + 1) := hcommdiff
  have hmain : ∀ (n : ℕ), ∀ (d : D), (below d).card = n →
      ∀ (m : K →₀ ℕ), ∀ i j, (((E i j).coeff d).coeff m) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro d hcard m
      have hinner : ∀ (r : ℕ), ∀ (m : K →₀ ℕ), Finsupp.degree m = r →
          ∀ i j, (((E i j).coeff d).coeff m) = 0 := by
        intro r
        induction r using Nat.strong_induction_on with
        | ind r ihr =>
          intro m hmdeg i j
          by_cases hdm : d = 0 ∧ m = 0
          · rcases hdm with ⟨rfl, rfl⟩
            simp only [E, Matrix.sub_apply, NovikovSeries.coeff_sub,
              SuperMvPowerSeries.coeff_sub]
            rw [hA0 i j, sub_self]
          · have hdm' : d ≠ 0 ∨ m ≠ 0 := by
              by_contra hnot
              push Not at hnot
              exact hdm hnot
            have ih_small : ∀ (d1 : D) (m1 : K →₀ ℕ),
                (below d1).card < n ∨ (d1 = d ∧ Finsupp.degree m1 < r) →
                ∀ i j, (((E i j).coeff d1).coeff m1) = 0 := by
              intro d1 m1 hlt
              rcases hlt with hlt | ⟨hd1, hlt⟩
              · exact ih (below d1).card hlt d1 rfl m1
              · subst hd1
                exact ihr (Finsupp.degree m1) hlt m1 rfl
            have hEC : ∀ i j, (((E * C) i j).coeff d).coeff m = 0 := by
              intro i j
              rw [Matrix.mul_apply, NovikovSeries.coeff_sum, hsuper_sum]
              apply Finset.sum_eq_zero
              intro l _
              rw [NovikovSeries.coeff_mul (E i l) (C l j) d, hsuper_sum]
              apply Finset.sum_eq_zero
              intro pr hpr
              have hd : pr.1 + pr.2 = d := ((Set.Finite.mem_toFinset _).mp hpr).1
              by_cases hm : OddSquarefree p m
              · rw [SuperMvPowerSeries.coeff_mul ((E i l).coeff pr.1)
                  ((C l j).coeff pr.2) hm]
                apply Finset.sum_eq_zero
                intro qr hqr
                have hq : qr.1 + qr.2 = m :=
                  Finset.HasAntidiagonal.mem_antidiagonal.mp hqr
                by_cases hCz : (((C l j).coeff pr.2).coeff qr.2) = 0
                · have hpow : (AlgHom.id Ac Ac) ^ oddDegree p qr.1 =
                      AlgHom.id Ac Ac := one_pow _
                  rw [hpow, AlgHom.id_apply, hCz, mul_zero, smul_zero]
                · have hne : pr.2 ≠ 0 ∨ qr.2 ≠ 0 := by
                    by_contra hnot
                    push Not at hnot
                    rcases hnot with ⟨hp2, hq2⟩
                    rw [hp2, hq2] at hCz
                    exact hCz (hC0 l j)
                  have hsmall : (below pr.1).card < n ∨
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
                  have hEz : (((E i l).coeff pr.1).coeff qr.1) = 0 :=
                    ih_small pr.1 qr.1 hsmall i l
                  rw [hEz, zero_mul, smul_zero]
              · exact SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm
            have hstep : ∀ (k z : ℤ),
                (∀ i j, coef (E i j) d m k (z + 1) = 0) →
                ∀ i j, coef (E i j) d m k z = 0 := by
              intro k z hnext i j
              have hsplit : E * (cup + C) - cup * E =
                  (E * cup - cup * E) + E * C := by
                rw [Matrix.mul_add]
                abel
              have hleft : coef ((E * cup - cup * E) i j) d m k (z + 1) = 0 := by
                simp only [coef]
                rw [Matrix.sub_apply, NovikovSeries.coeff_sub,
                  SuperMvPowerSeries.coeff_sub, HahnSeries.coeff_sub,
                  AddMonoidAlgebra.coeff_sub_apply, sub_eq_zero]
                have hL : ((((((E * cup) i j).coeff d).coeff m).coeff k).coeff
                    (z + 1)) = 0 := by
                  rw [(const_matrix_mul_coeff p e cup E hcup_orig i j d m).2, hsum_coeff]
                  refine Finset.sum_eq_zero fun l _ => ?_
                  rw [hcup_entry l j, mul_comm]
                  exact hC_zero _ (cupMat l j) k (z + 1) (hnext i l)
                have hR : ((((((cup * E) i j).coeff d).coeff m).coeff k).coeff
                    (z + 1)) = 0 := by
                  rw [(const_matrix_mul_coeff p e cup E hcup_orig i j d m).1, hsum_coeff]
                  refine Finset.sum_eq_zero fun l _ => ?_
                  rw [hcup_entry i l]
                  exact hC_zero _ (cupMat i l) k (z + 1) (hnext l j)
                rw [hL, hR]
              have hright : coef ((E * C) i j) d m k (z + 1) = 0 := by
                change ((((((E * C) i j).coeff d).coeff m).coeff k).coeff (z + 1)) = 0
                rw [hEC i j, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero,
                  Finsupp.zero_apply]
              have hcomm0 : coef ((E * (cup + C) - cup * E) i j) d m k (z + 1) = 0 := by
                rw [hsplit, Matrix.add_apply, hcoef_add, hleft, hright, add_zero]
              have hmul := hrecE i j d m k z
              change (degD d + ((Finsupp.degree m : ℕ) : ℂ)) *
                  coef (E i j) d m k z =
                coef ((E * (cup + C) - cup * E) i j) d m k (z + 1) at hmul
              rw [hcomm0] at hmul
              exact (mul_eq_zero.mp hmul).resolve_left (hdeg d m hdm')
            have hvanish : ∀ (k z : ℤ) (i j : K), coef (E i j) d m k z = 0 := by
              intro k
              let Ssupp : Finset ℤ :=
                (Finset.univ : Finset (K × K)).biUnion fun ij =>
                  ((((E ij.1 ij.2).coeff d).coeff m).coeff k).coeff.support
              have hSempty : Ssupp = ∅ := by
                by_contra hne
                have hnon : Ssupp.Nonempty := Finset.ne_empty_iff_nonempty.mp hne
                let zmax : ℤ := Ssupp.max' hnon
                have hzmem : zmax ∈ Ssupp := Finset.max'_mem Ssupp hnon
                have hnext : ∀ i j, coef (E i j) d m k (zmax + 1) = 0 := by
                  intro i j
                  by_contra hc
                  have hmem : zmax + 1 ∈ Ssupp := Finset.mem_biUnion.mpr
                    ⟨(i, j), Finset.mem_univ _, Finsupp.mem_support_iff.mpr hc⟩
                  have hle : zmax + 1 ≤ zmax := Finset.le_max' Ssupp (zmax + 1) hmem
                  omega
                have hall0 := hstep k zmax hnext
                obtain ⟨ij, -, hij⟩ := Finset.mem_biUnion.mp hzmem
                exact (Finsupp.mem_support_iff.mp hij) (hall0 ij.1 ij.2)
              intro z i j
              by_contra hc
              have hmem : z ∈ Ssupp := Finset.mem_biUnion.mpr
                ⟨(i, j), Finset.mem_univ _, Finsupp.mem_support_iff.mpr hc⟩
              rw [hSempty] at hmem
              exact Finset.notMem_empty z hmem
            refine HahnSeries.ext (funext fun k => ?_)
            refine LaurentPolynomial.ext fun z => ?_
            simp only [HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero,
              Finsupp.zero_apply]
            exact hvanish k z i j
      intro i j
      exact hinner (Finsupp.degree m) m rfl i j
  have hE0 : E = 0 := by
    refine Matrix.ext fun i j => ?_
    refine NovikovSeries.ext fun d => ?_
    refine SuperMvPowerSeries.ext (funext fun m => ?_)
    exact hmain (below d).card d rfl m i j
  have hE0' : A - A' = 0 := by
    simpa [E] using hE0
  exact sub_eq_zero.mp hE0'

end HodgeAtoms
