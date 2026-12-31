module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading_coeff

public noncomputable section

open AlgebraicGeometry TauCeti
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical BigOperators

namespace HodgeAtoms

/-- At loop exponent zero the ordinary descendant fundamental solution in the power-series
presentation is the identity matrix, independently of the bulk parameter. -/
theorem descendantPowerSeriesEvaluation_loop_zero
    {J K Λ : Type} [Fintype J] [LinearOrder J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy)
    (M : Matrix J J (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (PowerSeries (LaurentSeries ℂ)) (PowerSeries (LaurentSeries ℂ))))
      D energy))
    (hchar : character 0 = 1) (hexp0 : exponent 0 = 0)
    (hM : IsDescendantPowerSeriesEvaluation Y b degree p D energy exponent character u M) :
    ∀ i j (d : D) (m : K →₀ ℕ) (k : ℤ),
      (PowerSeries.coeff 0 (((M i j).coeff d).coeff m)).coeff k =
        if d = 0 ∧ m = 0 ∧ k = 0 then (if i = j then (1 : ℂ) else 0) else 0 := by
  classical
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let Eff := effectiveNumericalCurveClasses Y.structureMap
  let c : J → J → D → (K →₀ ℕ) → ℤ → ℤ → ℂ := fun i j d m k z =>
    if z ≤ 0 then (PowerSeries.coeff (-z).toNat (((M i j).coeff d).coeff m)).coeff k else 0
  have hfam : IsDescendantCoefficientFamily Y b degree p D energy exponent character u c :=
    (isDescendantPowerSeriesEvaluation_iff Y b degree p D energy exponent character u M).mp hM
  rw [isDescendantCoefficientFamily_iff] at hfam
  obtain ⟨δ, hδhom, hval⟩ := hfam
  let Nc := Fintype.card J
  let a : Fin Nc ≃o J := Fintype.orderIsoFinOfCardEq J rfl
  let bFin : Module.Basis (Fin Nc) ℂ H := b.reindex a.symm.toEquiv
  let degFin : Fin Nc → ℕ := fun r => δ (a r)
  have hbFin_apply (r : Fin Nc) : bFin r = b (a r) := by
    simp [bFin, Module.Basis.reindex_apply]
  have hdegFin : ∀ r, ∃ x, bFin r = DirectSum.of _ (degFin r) x := by
    intro r
    obtain ⟨x, hx⟩ := hδhom (a r)
    exact ⟨x, by rw [hbFin_apply r]; exact hx⟩
  have hbFin_symm (j : J) : bFin (a.symm j) = b j := by
    rw [hbFin_apply, a.apply_symm_apply]
  let bulk (l : Λ × ℤ) (m : K →₀ ℕ) : H :=
    if h : l.1 ∈ D then
      ∑ r : J, ((((u r).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b r
    else 0
  let vj (j : J) : (Λ × ℤ) → (K →₀ ℕ) → Polynomial H := fun l m =>
    if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0
  let outj (j : J) : (Λ × ℤ) → (K →₀ ℕ) → ℤ → H := fun l m z =>
    if h : l.1 ∈ D then
      ∑ i : J, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) * c i j ⟨l.1, h⟩ m l.2 z) • b i
    else 0
  have hvalj (j : J) : OrdinaryFourierSolutionValue Y degree exponent character bulk (vj j) (outj j) :=
    hval j
  have hrepr_sum (coeff : J → ℂ) (i : J) :
      b.repr (∑ r : J, coeff r • b r) i = coeff i := by
    rw [map_sum, Finset.sum_apply', Finset.sum_eq_single i]
    · simp [map_smul, Module.Basis.repr_self]
    · intro r _ hri
      simp [map_smul, Module.Basis.repr_self, Finsupp.single_apply, hri]
    · intro hi; simp at hi
  have hvj_repr (j : J) (l : Λ × ℤ) (m : K →₀ ℕ) (q : ℕ) (r : Fin Nc) :
      bFin.repr ((vj j l m).coeff q) r =
        if l = 0 ∧ m = 0 ∧ q = 0 ∧ r = a.symm j then 1 else 0 := by
    dsimp only [vj]
    by_cases hlm : l = 0 ∧ m = 0
    · rw [if_pos hlm, Polynomial.coeff_C]
      by_cases hq : q = 0
      · rw [if_pos hq]
        have hsymm : b j = bFin (a.symm j) := (hbFin_symm j).symm
        rw [hsymm, Module.Basis.repr_self_apply]
        by_cases hr : r = a.symm j
        · subst hr; simp [hlm, hq]
        · have hne : a.symm j ≠ r := fun h => hr h.symm
          simp [hlm, hq, hr, hne]
      · rw [if_neg hq]
        have hcond : ¬ (l = 0 ∧ m = 0 ∧ q = 0 ∧ r = a.symm j) := by
          rintro ⟨_, _, h0, _⟩; exact hq h0
        rw [if_neg hcond]
        simp
    · rw [if_neg hlm]
      have hcond : ¬ (l = 0 ∧ m = 0 ∧ q = 0 ∧ r = a.symm j) := by
        rintro ⟨h, h2, _, _⟩; exact hlm ⟨h, h2⟩
      rw [if_neg hcond]
      simp
  have hout_zero (j : J) (d : D) (m : K →₀ ℕ) (k : ℤ) :
      outj j (d.val, k) m 0 = if d = 0 ∧ m = 0 ∧ k = 0 then b j else 0 := by
    obtain ⟨B, cor, _hIn, hVal⟩ :=
      (ordinaryFourierSolutionValue_def_rawTerm Y degree exponent character bulk (vj j)
        (outj j)).mp (hvalj j)
    let t0 : Eff × ℕ × Fin Nc × ((Λ × ℤ) × (K →₀ ℕ)) ×
        List (Fin Nc × ((Λ × ℤ) × (K →₀ ℕ))) :=
      (0, 0, a.symm j, ((0 : Λ × ℤ), (0 : K →₀ ℕ)), [])
    let raw := ordinaryFourierSolutionRawTerm degree exponent character bFin degFin B cor
      bulk (vj j) (d.val, k) m 0
    obtain ⟨_hfin, hout_eval⟩ := hVal Nc bFin degFin hdegFin (d.val, k) m 0
    have hsupp_mem (t : Eff × ℕ × Fin Nc × ((Λ × ℤ) × (K →₀ ℕ)) ×
        List (Fin Nc × ((Λ × ℤ) × (K →₀ ℕ)))) (ht : raw t ≠ 0) :
        t = t0 ∧ d = 0 ∧ m = 0 ∧ k = 0 := by
      rcases t with ⟨β, q, r0, vIndex, factors⟩
      have hguard_orig : ¬ (exponent β +
            ((vIndex :: factors.map Prod.snd).map Prod.fst).sum ≠ (d.val, k) ∨
          ((vIndex :: factors.map Prod.snd).map Prod.snd).sum ≠ m ∨
          (q : ℤ) < 0 ∨ ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ x, Odd (degree x) ∧ 1 < m x)) := by
        intro hg
        apply ht
        dsimp only [raw]
        rw [ordinaryFourierSolutionRawTerm_def]
        exact ite_eq_left hg
      have hguard := hguard_orig
      push Not at hguard
      obtain ⟨h_eq, h_m, h_zero, h_pair, h_odd⟩ := hguard
      have hcoeff_nz :
          (bFin.repr ((vj j vIndex.1 vIndex.2).coeff q) r0) *
            (factors.map fun x => bFin.repr (bulk x.2.1 x.2.2) x.1).prod ≠ 0 := by
        intro h0
        apply ht
        dsimp only [raw]
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        rw [if_neg hguard_orig]
        simp [h0]
      have hfirst : bFin.repr ((vj j vIndex.1 vIndex.2).coeff q) r0 ≠ 0 := by
        intro h0
        exact hcoeff_nz (by simp [h0])
      rw [hvj_repr] at hfirst
      have hvcond : vIndex.1 = 0 ∧ vIndex.2 = 0 ∧ q = 0 ∧ r0 = a.symm j := by
        by_contra hc
        exact hfirst (if_neg hc)
      rcases hvcond with ⟨hv1, hv2, hq, hr0⟩
      have hvIndex : vIndex = ((0 : Λ × ℤ), (0 : K →₀ ℕ)) := Prod.ext hv1 hv2
      have hG_nz : genusZeroFundamentalSolution B bFin
          (fun r => decide (degFin r % 2 = 1)) cor (bFin r0)
          (decide (degFin r0 % 2 = 1)) β
          (((factors.map Prod.fst : List (Fin Nc)) : Multiset (Fin Nc)).toFinsupp)
          (((q : ℕ) : ℤ) - 0).toNat ≠ 0 := by
        intro hG0
        have hG0' : genusZeroFundamentalSolution B bFin
            (fun r => decide (degFin r % 2 = 1)) cor (bFin r0)
            (decide (degFin r0 % 2 = 1)) β
            (((factors.map Prod.fst : List (Fin Nc)) : Multiset (Fin Nc)).toFinsupp) q = 0 := by
          simpa using hG0
        apply ht
        dsimp only [raw]
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        rw [if_neg hguard_orig]
        simp [hG0']
      rw [hq, hr0] at hG_nz
      have hG_nz' : genusZeroFundamentalSolution B bFin
          (fun r => decide (degFin r % 2 = 1)) cor (bFin (a.symm j))
          (decide (degFin (a.symm j) % 2 = 1)) β
          (((factors.map Prod.fst : List (Fin Nc)) : Multiset (Fin Nc)).toFinsupp) 0 ≠ 0 := by
        simpa using hG_nz
      rw [genusZeroFundamentalSolution_zero] at hG_nz'
      have hβp : β = 0 ∧
          (((factors.map Prod.fst : List (Fin Nc)) : Multiset (Fin Nc)).toFinsupp) = 0 := by
        by_contra hc
        exact hG_nz' (if_neg hc)
      obtain ⟨hβ, hpowers⟩ := hβp
      have hfactors_nil : factors = [] := by
        by_contra hne
        obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil factors hne
        let y : Fin Nc := x.1
        have hy : y ∈ factors.map Prod.fst := List.mem_map.mpr ⟨x, hx, rfl⟩
        have hyM : y ∈ ((factors.map Prod.fst : List (Fin Nc)) : Multiset (Fin Nc)) := by
          simpa using hy
        have hpos : 0 < Multiset.count y
            ((factors.map Prod.fst : List (Fin Nc)) : Multiset (Fin Nc)) :=
          Multiset.count_pos.mpr hyM
        have hpow : (((factors.map Prod.fst : List (Fin Nc)) :
            Multiset (Fin Nc)).toFinsupp) y = 0 := by
          rw [hpowers]; rfl
        rw [Multiset.toFinsupp_apply] at hpow
        omega
      have h_eq'' := h_eq
      have h_m'' := h_m
      rw [hvIndex, hfactors_nil] at h_eq'' h_m''
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        zero_add] at h_eq'' h_m''
      rw [hβ, hexp0] at h_eq''
      have hdval : d.val = 0 := by
        have hfst := congrArg Prod.fst h_eq''
        simpa using hfst.symm
      have hkval : k = 0 := by
        have hsnd := congrArg Prod.snd h_eq''
        simpa using hsnd.symm
      have hmval : m = (0 : K →₀ ℕ) := by
        simpa using h_m''.symm
      have hd : d = 0 := Subtype.ext hdval
      have ht : (β, q, r0, vIndex, factors) =
          (0, 0, a.symm j, ((0 : Λ × ℤ), (0 : K →₀ ℕ)), []) := by
        rw [hβ, hvIndex, hfactors_nil, hq, hr0]
      exact ⟨ht, hd, hmval, hkval⟩
    have hsupport : Function.support raw ⊆ ((({t0} : Finset _) : Set _)) := fun t ht => by
      simp only [Finset.mem_coe, Finset.mem_singleton]
      exact (hsupp_mem t ht).1
    rw [hout_eval, finsum_eq_sum_of_support_subset raw hsupport, Finset.sum_singleton]
    by_cases hcond : d = 0 ∧ m = 0 ∧ k = 0
    · rw [if_pos hcond]
      have hraw_t0 : raw t0 = b j := by
        rcases hcond with ⟨rfl, rfl, rfl⟩
        have hzero_val : ((0 : D).val) = (0 : Λ) := rfl
        dsimp only [raw, t0]
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          zero_add]
        have hguard_false : ¬ (
            exponent (0 : Eff) ≠ (((0 : D).val), (0 : ℤ)) ∨
            (0 : K →₀ ℕ) ≠ (0 : K →₀ ℕ) ∨
            ((0 : ℕ) : ℤ) < 0 ∨
            ¬ ([] : List (Fin Nc)).Pairwise (· ≤ ·) ∨
            ∃ x, Odd (degree x) ∧ 1 < (0 : K →₀ ℕ) x) := by
          rw [hzero_val, hexp0]
          push Not
          refine ⟨rfl, rfl, by norm_num, by simp, by simp⟩
        rw [if_neg hguard_false]
        have hword : (((((0 : Λ × ℤ), (0 : K →₀ ℕ)) ::
            List.map Prod.snd ([] : List (Fin Nc × ((Λ × ℤ) × (K →₀ ℕ))))).flatMap
            fun x => x.2.toMultiset.sort (· ≤ ·))) =
            ((0 : K →₀ ℕ).toMultiset.sort (· ≤ ·)) := by simp
        have hvj0 : bFin.repr ((vj j (0 : Λ × ℤ) (0 : K →₀ ℕ)).coeff 0)
            (a.symm j) = 1 := by
          rw [hvj_repr]; simp
        have hpowers : ((([] : List (Fin Nc)) : Multiset (Fin Nc)).toFinsupp) = 0 := by simp
        rw [hword, bulkKoszulSign_sort_get_eq_one_lead degree (0 : K →₀ ℕ), hvj0, hchar,
          hpowers]
        simp only [List.map_nil, List.prod_nil, mul_one, one_mul]
        simp only [Nat.cast_zero, Int.sub_zero, Int.toNat_zero, one_smul]
        rw [genusZeroFundamentalSolution_zero]
        simp [hbFin_symm]
      rw [hraw_t0]
    · rw [if_neg hcond]
      have hraw0 : raw t0 = 0 := by
        by_contra hne
        obtain ⟨_, hd, hm, hk⟩ := hsupp_mem t0 hne
        exact hcond ⟨hd, hm, hk⟩
      rw [hraw0]
  intro i j d m k
  have hout := hout_zero j d m k
  have hout' : outj j (d.val, k) m 0 =
      ∑ r : J, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ r) * c r j d m k 0) • b r := by
    dsimp only [outj]
    rw [dif_pos d.property]
  rw [hout'] at hout
  have hrepr := congrArg (fun x : H => b.repr x i) hout
  rw [hrepr_sum _ i] at hrepr
  have hRHS : b.repr (if d = 0 ∧ m = 0 ∧ k = 0 then b j else (0 : H)) i =
      if d = 0 ∧ m = 0 ∧ k = 0 then (if i = j then (1 : ℂ) else 0) else 0 := by
    by_cases hc : d = 0 ∧ m = 0 ∧ k = 0
    · rw [if_pos hc, if_pos hc]
      simp [Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
    · rw [if_neg hc, if_neg hc]
      simp
  rw [hRHS] at hrepr
  have hcval : c i j d m k 0 =
      (PowerSeries.coeff 0 (((M i j).coeff d).coeff m)).coeff k := by
    dsimp only [c]
    simp
  rw [← hcval]
  by_cases hc : d = 0 ∧ m = 0 ∧ k = 0
  · rw [if_pos hc] at hrepr
    have hm0 : m = 0 := hc.2.1
    subst hm0
    have hodd0 : TauCeti.oddDegree p (0 : K →₀ ℕ) = 0 := map_zero _
    rw [hodd0, zero_mul, pow_zero, one_mul] at hrepr
    rw [if_pos hc, hrepr]
  · rw [if_neg hc] at hrepr
    rw [if_neg hc]
    have hs : ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i)) ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp hrepr).resolve_left hs

end HodgeAtoms
