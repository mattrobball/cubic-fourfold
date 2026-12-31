module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.coneBulkCompletedAlgebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Data.Finsupp.Antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.slice_series_antidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.slice_series_sign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.product_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit
import TauCeti.RingTheory.NovikovSeries.Multiplication
import TauCeti.RingTheory.SuperMvPowerSeries.Basic

/-!
The part of the completed cone-bulk ring in the slice variables, read as a Novikov series of signed
power series.
-/

public noncomputable section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Idx[" d "]" =>
  (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "𝒮(" p "," e "," A ")" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Mon[" d "," τ "," n "]" =>
  ((Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n),
    Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support) : Idx[d])

open Classical in
/-- The coefficient function underlying the slice substitution: at the curve class `β` and the
slice monomial `n`, the coefficient is `j` of the coefficient of the monomial of the bulk
variables that carries the exponent `n` through `τ`. -/
private noncomputable def coneBulkSliceSeriesFun
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (e : M →+ ℝ) (hfin : ∀ c : ℝ, {β | e β < c}.Finite)
    {K : Type} [Fintype K] [LinearOrder K] (p : K → ZMod 2)
    (τ : K ↪ {a : ℕ // 0 < a})
    {A : Type} [CommRing A] (j : S →+* A) :
    coneBulkCompletedAlgebra data → 𝒮(p, e, A) :=
  fun y =>
    NovikovSeries.mk
      (fun β => SuperMvPowerSeries.mk
        (fun n => if OddSquarefree p n
          then j (coneBulkCoefficient data β Mon[d,τ,n] y) else 0)
        (fun hJ => ite_eq_right hJ))
      (fun C => (hfin C).subset fun _ hβ => hβ.2)

open Classical in
/-- The coefficient of the slice series at `(β, n)` is the chosen coefficient of the input, read
through `j` at the slice monomial `n`. -/
private theorem coneBulkSliceSeriesFun_coeff
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (e : M →+ ℝ) (hfin : ∀ c : ℝ, {β | e β < c}.Finite)
    {K : Type} [Fintype K] [LinearOrder K] (p : K → ZMod 2)
    (τ : K ↪ {a : ℕ // 0 < a})
    {A : Type} [CommRing A] (j : S →+* A)
    (y : coneBulkCompletedAlgebra data) (β : M) (n : K →₀ ℕ) :
    ((coneBulkSliceSeriesFun data e hfin p τ j y).coeff β).coeff n =
      if OddSquarefree p n then j (coneBulkCoefficient data β Mon[d,τ,n] y) else 0 :=
  rfl

/-- Let the slice variables be the bulk variables numbered by an increasing map `τ`. Reading off the
coefficients of the monomials in the slice variables, and applying `j` to them, is a ring
homomorphism from the completed cone-bulk ring to Novikov series of signed power series. -/
theorem coneBulkSliceSeries_exists
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (e : M →+ ℝ) (hpos : ∀ β, β ≠ 0 → 0 < e β) (hfin : ∀ c : ℝ, {β | e β < c}.Finite)
    {K : Type} [Fintype K] [LinearOrder K] (p : K → ZMod 2)
    (τ : K ↪ {a : ℕ // 0 < a}) (hτ : StrictMono τ) (hp : ∀ i, p i = (d (τ i) : ZMod 2))
    {A : Type} [CommRing A] (j : S →+* A) :
    ∃ ρ : coneBulkCompletedAlgebra data →+* 𝒮(p,e,A),
      ∀ y β n, OddSquarefree p n →
        ((ρ y).coeff β).coeff n = j (coneBulkCoefficient data β Mon[d,τ,n] y) := by
  classical
  -- The energy bounds give an antidiagonal on the curve classes.
  have hfinM : ∀ β : M, {p : M × M | p.1 + p.2 = β}.Finite := by
    intro β
    have hA : {x : M | e x < e β + 1}.Finite := hfin (e β + 1)
    refine Set.Finite.subset (hA.prod hA) fun r hr => ?_
    rw [Set.mem_ofPred_eq] at hr ⊢
    have h1 : 0 ≤ e r.1 := by
      rcases eq_or_ne r.1 0 with h0 | h
      · simp [h0, map_zero e]
      · exact (hpos _ h).le
    have h2 : 0 ≤ e r.2 := by
      rcases eq_or_ne r.2 0 with h0 | h
      · simp [h0, map_zero e]
      · exact (hpos _ h).le
    have hsum : e r.1 + e r.2 = e β := by rw [← map_add, hr]
    refine ⟨?_, ?_⟩
    · have h3 : e r.1 ≤ e r.1 + e r.2 := le_add_of_nonneg_right h2
      rw [hsum] at h3
      exact lt_of_le_of_lt h3 (lt_add_of_pos_right _ zero_lt_one)
    · have h3 : e r.2 ≤ e r.1 + e r.2 := le_add_of_nonneg_left h1
      rw [hsum] at h3
      exact lt_of_le_of_lt h3 (lt_add_of_pos_right _ zero_lt_one)
  letI : Finset.HasAntidiagonal M :=
    { antidiagonal := fun β => (hfinM β).toFinset
      mem_antidiagonal := by intro β p; rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] }
  -- Splitting off exponents with squarefree odd part.
  have heven_odd : ∀ j : {a : ℕ // 0 < a}, Even (d j) ∨ Odd (d j) := fun j =>
    Nat.even_or_odd (d j)
  have hMon_zero : ∀ m : K →₀ ℕ, (Mon[d,τ,m] : Idx[d]) = (0, ∅) → m = 0 := by
    intro m hm0
    have hw : Finsupp.mapDomain τ m = 0 := by
      ext j
      by_cases hj : j ∈ Set.range τ
      · obtain ⟨k, rfl⟩ := hj
        rcases heven_odd (τ k) with hje | hjo
        · have h1 : (Mon[d,τ,m]).1 = 0 := congrArg Prod.fst hm0
          exact congrArg (fun P : EvenIdx[d] →₀ ℕ => P ⟨τ k, hje⟩) h1
        · have h2 : (Mon[d,τ,m]).2 = ∅ := congrArg Prod.snd hm0
          by_contra hne
          have h3 : τ k ∈ (Finsupp.mapDomain τ m).support :=
            Finsupp.mem_support_iff.mpr hne
          have h4 : (⟨τ k, hjo⟩ : OddIdx[d]) ∈ (Mon[d,τ,m]).2 :=
            Finset.mem_subtype.mpr h3
          rw [h2] at h4
          exact Finset.notMem_empty _ h4
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hj, Finsupp.zero_apply]
    have h5 : m.support.image τ = ∅ := by
      have h6 : (Finsupp.mapDomain τ m).support = m.support.image τ :=
        Finsupp.support_mapDomain_of_nonneg (fun _ => Nat.zero_le _) τ
      rw [hw] at h6
      rw [Finsupp.support_zero] at h6
      exact h6.symm
    rw [Finset.image_eq_empty] at h5
    exact Finsupp.support_eq_empty.mp h5
  -- The homomorphism, as a function on elements of the completed ring.
  refine ⟨{
    toFun := coneBulkSliceSeriesFun data e hfin p τ j
    map_add' := by
      intro y₁ y₂
      apply TauCeti.NovikovSeries.ext
      intro β
      apply TauCeti.SuperMvPowerSeries.ext_of_oddSquarefree
      intro n hn
      rw [coneBulkSliceSeriesFun_coeff, TauCeti.NovikovSeries.coeff_add,
        TauCeti.SuperMvPowerSeries.coeff_add,
        coneBulkSliceSeriesFun_coeff, coneBulkSliceSeriesFun_coeff,
        ite_eq_left hn, ite_eq_left hn, ite_eq_left hn,
        map_add (coneBulkCoefficient data β Mon[d,τ,n]), map_add j]
    map_zero' := by
      apply TauCeti.NovikovSeries.ext
      intro β
      apply TauCeti.SuperMvPowerSeries.ext_of_oddSquarefree
      intro n hn
      rw [coneBulkSliceSeriesFun_coeff, ite_eq_left hn,
        map_zero (coneBulkCoefficient data β Mon[d,τ,n]), map_zero j,
        TauCeti.NovikovSeries.coeff_zero, TauCeti.SuperMvPowerSeries.coeff_zero]
    map_one' := by
      apply TauCeti.NovikovSeries.ext
      intro β
      apply TauCeti.SuperMvPowerSeries.ext_of_oddSquarefree
      intro n hn
      have key : (if OddSquarefree p n
            then j (coneBulkCoefficient data β Mon[d,τ,n]
              (1 : coneBulkCompletedAlgebra data))
            else 0) =
          (if β = 0 ∧ Mon[d,τ,n] = (0, ∅) then (1 : A) else 0) := by
        rw [ite_eq_left hn, coneBulkCoefficient_one_eq_ite data β Mon[d,τ,n]]
        by_cases h : β = 0 ∧ Mon[d,τ,n] = (0, ∅)
        · rw [ite_eq_left h, ite_eq_left h, map_one j]
        · rw [ite_eq_right h, ite_eq_right h, map_zero j]
      rw [coneBulkSliceSeriesFun_coeff, key]
      have key1 : ((1 : 𝒮(p,e,A)).coeff β).coeff n =
          if β = 0 then (if n = 0 then (1 : A) else 0) else 0 := by
        classical
        rw [TauCeti.NovikovSeries.one_def]
        by_cases hβ : β = 0
        · subst hβ
          rw [TauCeti.NovikovSeries.coeff_single_same,
            TauCeti.SuperMvPowerSeries.coeff_one, ite_eq_left (rfl : (0 : M) = 0)]
        · rw [TauCeti.NovikovSeries.coeff_single_of_ne hβ 1,
            TauCeti.SuperMvPowerSeries.coeff_zero, ite_eq_right hβ]
      rw [key1]
      have hMon0 : (Mon[d,τ,(0 : K →₀ ℕ)] : Idx[d]) = (0, ∅) := by
        refine Prod.ext_iff.mpr ⟨?_, ?_⟩
        · show Finsupp.subtypeDomain (fun j => Even (d j))
            (Finsupp.mapDomain τ (0 : K →₀ ℕ)) = 0
          rw [Finsupp.mapDomain_zero, Finsupp.subtypeDomain_zero]
        · show Finset.subtype (fun j => Odd (d j))
            (Finsupp.mapDomain τ (0 : K →₀ ℕ)).support = ∅
          rw [Finsupp.mapDomain_zero, Finsupp.support_zero,
            Finset.subtype_eq_empty.mpr fun _ _ => Finset.notMem_empty _]
      by_cases hβ : β = 0
      · by_cases hn0 : n = 0
        · subst hβ
          subst hn0
          rw [ite_eq_left ⟨rfl, hMon0⟩, ite_eq_left (rfl : (0 : M) = 0),
            ite_eq_left (rfl : (0 : K →₀ ℕ) = 0)]
        · rw [ite_eq_right (fun h => hn0 (hMon_zero n h.2)), ite_eq_left hβ,
            ite_eq_right hn0]
      · rw [ite_eq_right (fun h => hβ h.1), ite_eq_right hβ]
    map_mul' := by
      intro x y
      apply TauCeti.NovikovSeries.ext
      intro β
      apply TauCeti.SuperMvPowerSeries.ext_of_oddSquarefree
      intro n hn
      have hle_left : ∀ {a b : K →₀ ℕ}, a + b = n → a ≤ n := fun {a b} h =>
        Finsupp.le_def.mpr fun i => by
          rw [← h, Finsupp.add_apply]
          exact Nat.le_add_right _ _
      have hle_right : ∀ {a b : K →₀ ℕ}, a + b = n → b ≤ n := fun {a b} h =>
        Finsupp.le_def.mpr fun i => by
          rw [← h, Finsupp.add_apply]
          exact Nat.le_add_left _ _
      -- The coefficients of a fixed element, as functions of the odd-squarefree `n`.
      have hcoeff : ∀ (t : coneBulkCompletedAlgebra data) (β' : M) (m : K →₀ ℕ),
          OddSquarefree p m →
          ((coneBulkSliceSeriesFun data e hfin p τ j t).coeff β').coeff m =
            j (coneBulkCoefficient data β' Mon[d,τ,m] t) :=
        fun _ _ _ hm => by rw [coneBulkSliceSeriesFun_coeff, ite_eq_left hm]
      have keyL : ((coneBulkSliceSeriesFun data e hfin p τ j (x * y)).coeff β).coeff n =
          j (coneBulkCoefficient data β Mon[d,τ,n] (x * y)) := hcoeff (x * y) β n hn
      rw [keyL, coneBulkCoefficient_mul data x y β Mon[d,τ,n]]
      simp only [map_sum j, map_zsmul j, map_mul j]
      -- The odd parts of the two slices are compatible with a decomposition of `n`.
      have hsd : ∀ a b : K →₀ ℕ, a + b = n →
          (Mon[d,τ,b]).2 = (Mon[d,τ,n]).2 \ (Mon[d,τ,a]).2 := by
        intro a b hab
        have hnk : ∀ k : K, n k = a k + b k := fun k => by
          rw [← hab, Finsupp.add_apply]
        ext ⟨j, hj⟩
        have hmem : ∀ m : K →₀ ℕ, ⟨j, hj⟩ ∈ (Mon[d,τ,m]).2 ↔
            ∃ k : K, τ k = j ∧ m k ≠ 0 := by
          intro m
          rw [Finset.mem_subtype,
            Finsupp.support_mapDomain_of_nonneg (fun _ => Nat.zero_le _) τ]
          constructor
          · rintro h
            rcases Finset.mem_image.mp h with ⟨k, hk, rfl⟩
            exact ⟨k, rfl, Finsupp.mem_support_iff.mp hk⟩
          · rintro ⟨k, rfl, hk⟩
            exact Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr hk, rfl⟩
        have hk1 : ∀ k : K, τ k = j → p k = 1 := fun k h => by
          have h1 : p k = (d (τ k) : ZMod 2) := hp k
          rw [h] at h1
          rw [h1]
          exact ZMod.natCast_eq_one_iff_odd.mpr hj
        rw [hmem b, Finset.mem_sdiff, hmem n, hmem a]
        constructor
        · rintro ⟨k, rfl, hk⟩
          have hOS : n k ≤ 1 := oddSquarefree_iff.mp hn k (hk1 k rfl)
          rw [hnk k] at hOS
          refine ⟨⟨k, rfl, by have h2 := hnk k; omega⟩, fun h => ?_⟩
          obtain ⟨k', hk', hk2⟩ := h
          have hkk : k' = k := τ.injective hk'
          subst hkk
          omega
        · rintro ⟨⟨k, rfl, hkN⟩, hna⟩
          have ha0 : a k = 0 := by
            by_contra hne
            exact hna ⟨k, rfl, hne⟩
          refine ⟨k, rfl, by have h2 := hnk k; omega⟩
      -- The two slices are determined by their decomposition of `n`.
      have hMon_apply_even : ∀ (m : K →₀ ℕ) (k : K) (hje : Even (d (τ k))),
          (Mon[d,τ,m]).1 ⟨τ k, hje⟩ = m k := fun m k hje => by
        rw [show (Mon[d,τ,m]).1 = Finsupp.subtypeDomain (fun j => Even (d j))
            (Finsupp.mapDomain τ m) from rfl,
          Finsupp.subtypeDomain_apply]
        exact Finsupp.mapDomain_apply_of_injective τ.injective m k
      have hMon_apply_odd : ∀ (m : K →₀ ℕ) (k : K) (hjo : Odd (d (τ k))),
          (⟨τ k, hjo⟩ : OddIdx[d]) ∈ (Mon[d,τ,m]).2 ↔ m k ≠ 0 := fun m k hjo => by
        rw [Finset.mem_subtype,
          Finsupp.support_mapDomain_of_nonneg (fun _ => Nat.zero_le _) τ]
        constructor
        · rintro h
          rcases Finset.mem_image.mp h with ⟨j, hj, hje⟩
          rw [Finsupp.mem_support_iff] at hj
          rw [← τ.injective hje]
          exact hj
        · intro h
          exact Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr h, rfl⟩
      have hMon_inj : ∀ m m' : K →₀ ℕ, m ≤ n → m' ≤ n →
          (Mon[d,τ,m] : Idx[d]) = (Mon[d,τ,m'] : Idx[d]) → m = m' := by
        intro m m' hm hm' h
        ext k
        have h12 := congrArg Prod.fst h
        have h3 := congrArg Prod.snd h
        rcases heven_odd (τ k) with hje | hjo
        · have h4 := congrArg (fun P : EvenIdx[d] →₀ ℕ => P ⟨τ k, hje⟩) h12
          rwa [hMon_apply_even m k hje, hMon_apply_even m' k hje] at h4
        · have hk1 : p k = 1 := (hp k).trans (ZMod.natCast_eq_one_iff_odd.mpr hjo)
          have hOS : n k ≤ 1 := oddSquarefree_iff.mp hn k hk1
          have hm1 : m k ≤ n k := Finsupp.le_def.mp hm k
          have hm1' : m' k ≤ n k := Finsupp.le_def.mp hm' k
          have hmem1 := hMon_apply_odd m k hjo
          have hmem1' := hMon_apply_odd m' k hjo
          have htrans : (⟨τ k, hjo⟩ : OddIdx[d]) ∈ (Mon[d,τ,m]).2 ↔
              (⟨τ k, hjo⟩ : OddIdx[d]) ∈ (Mon[d,τ,m']).2 := by rw [h3]
          by_cases h1 : m k = 0
          · by_cases h2 : m' k = 0
            · rw [h1, h2]
            · exfalso
              have h6 := hmem1'.mpr h2
              rw [← htrans] at h6
              exact hmem1.mp h6 h1
          · by_cases h2 : m' k = 0
            · exfalso
              have h6 := hmem1.mpr h1
              rw [htrans] at h6
              exact hmem1'.mp h6 h2
            · have h7 : m k = 1 := by omega
              have h8 : m' k = 1 := by omega
              omega
      -- The sum over the splittings equals the sum over the decompositions of `n`.
      have hR2 : ∀ (β' : M) (x' y' : coneBulkCompletedAlgebra data),
          (∑ e ∈ Finset.HasAntidiagonal.antidiagonal β',
            ∑ P ∈ Finset.HasAntidiagonal.antidiagonal (Mon[d,τ,n]).1,
              ∑ s ∈ (Mon[d,τ,n]).2.powerset,
                oddMonomialSign d s ((Mon[d,τ,n]).2 \ s) •
                  (j (coneBulkCoefficient data e.1 (P.1, s) x') *
                    j (coneBulkCoefficient data e.2 (P.2, (Mon[d,τ,n]).2 \ s) y')))
          = (∑ e ∈ Finset.HasAntidiagonal.antidiagonal β', ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n,
              ((-1 : ℤˣ) ^ koszulExponent p q.1 q.2) •
                (j (coneBulkCoefficient data e.1 Mon[d,τ,q.1] x') *
                  j (coneBulkCoefficient data e.2 Mon[d,τ,q.2] y'))) := by
        intro β' x' y'
        refine Finset.sum_congr rfl fun e _ => ?_
        have hTinj : Set.InjOn (fun q : (K →₀ ℕ) × (K →₀ ℕ) =>
            (((Mon[d,τ,q.1]).1, (Mon[d,τ,q.2]).1), (Mon[d,τ,q.1]).2))
            ↑(Finset.HasAntidiagonal.antidiagonal n) := by
          intro q hq q' hq' hqq
          dsimp only at hqq
          have hab : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
          have hab' : q'.1 + q'.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq'
          have hfst := (Prod.ext_iff.mp hqq).1
          have h3 : (Mon[d,τ,q.1]).2 = (Mon[d,τ,q'.1]).2 := (Prod.ext_iff.mp hqq).2
          have h1 := (Prod.ext_iff.mp hfst).1
          have h2 := (Prod.ext_iff.mp hfst).2
          have ha : q.1 = q'.1 := hMon_inj q.1 q'.1
            (hle_left hab) (hle_left hab') (Prod.ext_iff.mpr ⟨h1, h3⟩)
          have hs_q : (Mon[d,τ,q.2]).2 = (Mon[d,τ,n]).2 \ (Mon[d,τ,q.1]).2 :=
            hsd q.1 q.2 hab
          have hs_q' : (Mon[d,τ,q'.2]).2 = (Mon[d,τ,n]).2 \ (Mon[d,τ,q'.1]).2 :=
            hsd q'.1 q'.2 hab'
          have hb : q.2 = q'.2 := by
            have h4 : (Mon[d,τ,q.2] : Idx[d]) = (Mon[d,τ,q'.2] : Idx[d]) :=
              Prod.ext_iff.mpr ⟨h2, by rw [hs_q, hs_q', h3]⟩
            exact hMon_inj q.2 q'.2 (hle_right hab) (hle_right hab') h4
          exact Prod.ext_iff.mpr ⟨ha, hb⟩
        rw [← Finset.sum_product',
          ← sliceMon_antidiagonal_image hτ hp hn, Finset.sum_image hTinj]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hab : q.1 + q.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
        dsimp only
        rw [← hsd q.1 q.2 hab, HodgeAtoms.oddMonomialSign_sliceMon hτ hp hn hab,
          Units.smul_def, Units.val_pow_eq_pow_val, Units.val_neg,
          Units.val_one]
      rw [hR2 β x y]
      rw [TauCeti.NovikovSeries.coeff_mul_eq_sum
        (s := Finset.HasAntidiagonal.antidiagonal β)
        (fun p hp => Finset.HasAntidiagonal.mem_antidiagonal.mp hp)
        (fun u v huv _ _ => Finset.HasAntidiagonal.mem_antidiagonal.mpr huv)]
      have hsum : ∀ {ι : Type} (s : Finset ι) (f : ι → SuperMvPowerSeries p (AlgHom.id A A)),
          (∑ r ∈ s, f r).coeff n = ∑ r ∈ s, (f r).coeff n := by
        intro ι s f
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
            simp only [Finset.sum_insert ha, TauCeti.SuperMvPowerSeries.coeff_add, ih]
      rw [hsum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [TauCeti.SuperMvPowerSeries.coeff_mul _ _ hn]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq1 : OddSquarefree p q.1 :=
        hn.mono (hle_left (Finset.HasAntidiagonal.mem_antidiagonal.mp hq))
      have hq2 : OddSquarefree p q.2 :=
        hn.mono (hle_right (Finset.HasAntidiagonal.mem_antidiagonal.mp hq))
      have e1 : ∀ (m : ℕ) (a : A), ((AlgHom.id A A) ^ m) a = a := by
        intro m a
        induction m with
        | zero => rfl
        | succ k ih => rw [pow_succ]; exact ih
      rw [hcoeff x r.1 q.1 hq1, hcoeff y r.2 q.2 hq2, e1 (oddDegree p q.1)]
  }, ?_⟩
  intro y β n hnOS
  show ((coneBulkSliceSeriesFun data e hfin p τ j y).coeff β).coeff n =
    j (coneBulkCoefficient data β Mon[d,τ,n] y)
  rw [coneBulkSliceSeriesFun_coeff, ite_eq_left hnOS]
end HodgeAtoms
