module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Multiset.Sort
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import Mathlib.RingTheory.HahnSeries.Multiplication

public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The normal-ordered monomial product over `n.support.sort` equals the product over the sorted
multiset word `n.toMultiset.sort (· ≤ ·)`. -/
theorem monomial_sortedList_eq
    {K A : Type*} [LinearOrder K] [Monoid A]
    (V : K → A) (n : K →₀ ℕ) :
    (List.map (fun i => V i ^ n i) (n.support.sort)).prod =
      ((n.toMultiset.sort (· ≤ ·)).map V).prod := by
  classical
  have hprod : ∀ s : List K,
      (s.map fun i => V i ^ n i).prod =
        ((s.flatMap fun i => List.replicate (n i) i).map V).prod := by
    intro s
    induction s with
    | nil => rfl
    | cons a s ih =>
      rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append,
        List.prod_append, List.map_replicate, List.prod_replicate]
  rw [hprod]
  congr 2
  have hpair : ∀ s : List K, s.Pairwise (· ≤ ·) →
      (s.flatMap fun i => List.replicate (n i) i).Pairwise (· ≤ ·) := by
    intro s hs
    induction s with
    | nil => simp
    | cons a s ih =>
      obtain ⟨ha, hs'⟩ := List.pairwise_cons.mp hs
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hs', fun x hx y hy => ?_⟩
      rw [List.mem_replicate] at hx
      obtain ⟨b, hb, hyb⟩ := List.mem_flatMap.mp hy
      rw [List.mem_replicate] at hyb
      rw [hx.2, hyb.2]
      exact ha b hb
  have hcount : ∀ (s : List K), s.Nodup → ∀ x : K,
      ((s.flatMap fun i => List.replicate (n i) i) : Multiset K).count x =
        if x ∈ s then n x else 0 := by
    intro s hs
    induction s with
    | nil => intro x; simp
    | cons a s ih =>
      obtain ⟨has, hs'⟩ := List.nodup_cons.mp hs
      intro x
      rw [List.flatMap_cons, ← Multiset.coe_add, Multiset.count_add, ih hs' x]
      have hrep : ((List.replicate (n a) a : List K) : Multiset K).count x =
          if x = a then n a else 0 := by
        by_cases hxa : x = a
        · subst hxa
          simp
        · rw [Multiset.coe_count, List.count_replicate]
          have hbeq : ¬ ((a == x) = true) := by
            simpa [beq_iff_eq, Ne.symm hxa]
          rw [if_neg hbeq, if_neg hxa]
      rw [hrep]
      by_cases hxa : x = a
      · subst hxa
        simp [has]
      · simp [hxa]
  have hperm : (n.support.sort.flatMap fun i => List.replicate (n i) i).Perm
      (n.toMultiset.sort (· ≤ ·)) := by
    rw [← Multiset.coe_eq_coe]
    ext x
    rw [hcount _ (Finset.sort_nodup _ _) x, Multiset.sort_eq, Finsupp.count_toMultiset]
    by_cases hx : x ∈ n.support.sort
    · rw [ite_eq_left hx]
    · rw [ite_eq_right hx]
      have hns : x ∉ n.support := fun h => hx ((Finset.mem_sort _).mpr h)
      exact (Finsupp.notMem_support_iff.mp hns).symm
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (hpair _ (Finset.pairwise_sort _ _)) (Multiset.pairwise_sort _ _)

/-- Lower bound on total Laurent exponent and finiteness of nonzero factor-position lists for any
ordered list of coordinate labels `L`. -/
theorem factorLists_bounded_and_finite
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : K → 𝒮(p, e, LaurentSeries ℂ))
    (L : List K) :
    ∀ (d₂ : D) (m : K →₀ ℕ),
      (∃ q₀ : ℤ, ∀ l : List (K × (D × (K →₀ ℕ) × ℤ)),
        l.map Prod.fst = L →
        (l.map fun x => x.2.1).sum = d₂ →
        (l.map fun x => x.2.2.1).sum = m →
        (∀ x ∈ l, (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0) →
        q₀ ≤ (l.map fun x => x.2.2.2).sum) ∧
      (∀ q : ℤ, {l : List (K × (D × (K →₀ ℕ) × ℤ)) |
        l.map Prod.fst = L ∧
        (l.map fun x => x.2.1).sum = d₂ ∧
        (l.map fun x => x.2.2.1).sum = m ∧
        (l.map fun x => x.2.2.2).sum = q ∧
        ∀ x ∈ l, (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0}.Finite) := by
  classical
  induction L with
  | nil =>
    intro d₂ m
    refine ⟨⟨0, fun l hl _ _ _ => ?_⟩, fun q => ?_⟩
    · have hnil : l = [] := List.map_eq_nil_iff.mp hl
      subst hnil
      simp
    · refine (Set.finite_singleton ([] : List (K × (D × (K →₀ ℕ) × ℤ)))).subset fun l hl => ?_
      exact Set.mem_singleton_iff.mpr (List.map_eq_nil_iff.mp hl.1)
  | cons a L' ih =>
    intro d₂ m
    let Sd : Finset (D × D) := (finite_add_eq_of_energy hp hfin d₂).toFinset
    let Sm : Finset ((K →₀ ℕ) × (K →₀ ℕ)) := Finset.HasAntidiagonal.antidiagonal m
    let P : Finset ((D × D) × ((K →₀ ℕ) × (K →₀ ℕ))) := Sd ×ˢ Sm
    let qh (dh : D) (mh : K →₀ ℕ) : ℤ :=
      if hne : (((u a).coeff dh).coeff mh).support.Nonempty then
        (((u a).coeff dh).coeff mh).isPWO_support.isWF.min hne
      else 0
    have hqh : ∀ (dh : D) (mh : K →₀ ℕ) (k : ℤ),
        (((u a).coeff dh).coeff mh).coeff k ≠ 0 → qh dh mh ≤ k := by
      intro dh mh k hk
      have hmem : k ∈ (((u a).coeff dh).coeff mh).support :=
        (HahnSeries.mem_support _ _).mpr hk
      have hne : (((u a).coeff dh).coeff mh).support.Nonempty := ⟨k, hmem⟩
      dsimp only [qh]
      rw [dif_pos hne]
      exact Set.IsWF.min_le _ hne hmem
    let qt (dt : D) (mt : K →₀ ℕ) : ℤ := Classical.choose (ih dt mt).1
    have hqt : ∀ (dt : D) (mt : K →₀ ℕ) (lt : List (K × (D × (K →₀ ℕ) × ℤ))),
        lt.map Prod.fst = L' →
        (lt.map fun x => x.2.1).sum = dt →
        (lt.map fun x => x.2.2.1).sum = mt →
        (∀ x ∈ lt, (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0) →
        qt dt mt ≤ (lt.map fun x => x.2.2.2).sum :=
      fun dt mt => Classical.choose_spec (ih dt mt).1
    constructor
    · by_cases hP : P.Nonempty
      · let vals : Finset ℤ := P.image fun x => qh x.1.1 x.2.1 + qt x.1.2 x.2.2
        have hvals : vals.Nonempty := hP.image _
        refine ⟨vals.min' hvals, fun l hl hd hm hnz => ?_⟩
        cases l with
        | nil => simp at hl
        | cons x lt =>
          simp only [List.map_cons, List.cons.injEq] at hl
          rcases hl with ⟨hxa, hlt⟩
          rw [List.map_cons, List.sum_cons] at hd hm
          have hmemP : ((x.2.1, (lt.map fun y => y.2.1).sum),
              (x.2.2.1, (lt.map fun y => y.2.2.1).sum)) ∈ P :=
            Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hd,
              Finset.HasAntidiagonal.mem_antidiagonal.mpr hm⟩
          have hle1 : qh x.2.1 x.2.2.1 ≤ x.2.2.2 := by
            apply hqh
            have hx := hnz x (List.mem_cons_self ..)
            rwa [hxa] at hx
          have hle2 : qt (lt.map fun y => y.2.1).sum (lt.map fun y => y.2.2.1).sum ≤
              (lt.map fun y => y.2.2.2).sum :=
            hqt _ _ lt hlt rfl rfl (fun y hy => hnz y (List.mem_cons_of_mem _ hy))
          have hmin : vals.min' hvals ≤
              qh x.2.1 x.2.2.1 + qt (lt.map fun y => y.2.1).sum (lt.map fun y => y.2.2.1).sum :=
            Finset.min'_le vals _ (Finset.mem_image.mpr ⟨_, hmemP, rfl⟩)
          rw [List.map_cons, List.sum_cons]
          omega
      · refine ⟨0, fun l hl hd hm _ => ?_⟩
        cases l with
        | nil => simp at hl
        | cons x lt =>
          rw [List.map_cons, List.sum_cons] at hd hm
          have hmemP : ((x.2.1, (lt.map fun y => y.2.1).sum),
              (x.2.2.1, (lt.map fun y => y.2.2.1).sum)) ∈ P :=
            Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hd,
              Finset.HasAntidiagonal.mem_antidiagonal.mpr hm⟩
          exact absurd ⟨_, hmemP⟩ hP
    · intro q
      let Big : Set (List (K × (D × (K →₀ ℕ) × ℤ))) :=
        ⋃ x ∈ (↑P : Set ((D × D) × ((K →₀ ℕ) × (K →₀ ℕ)))),
          ⋃ q₁ ∈ (Finset.Icc (qh x.1.1 x.2.1) (q - qt x.1.2 x.2.2) : Set ℤ),
            (fun lt => (a, (x.1.1, x.2.1, q₁)) :: lt) ''
              {lt : List (K × (D × (K →₀ ℕ) × ℤ)) |
                lt.map Prod.fst = L' ∧
                (lt.map (fun y : K × (D × (K →₀ ℕ) × ℤ) => y.2.1)).sum = x.1.2 ∧
                (lt.map (fun y : K × (D × (K →₀ ℕ) × ℤ) => y.2.2.1)).sum = x.2.2 ∧
                (lt.map (fun y : K × (D × (K →₀ ℕ) × ℤ) => y.2.2.2)).sum = q - q₁ ∧
                ∀ y ∈ lt, (((u y.1).coeff y.2.1).coeff y.2.2.1).coeff y.2.2.2 ≠ 0}
      have hBigFin : Big.Finite := by
        refine (P.finite_toSet).biUnion fun x _ => ?_
        refine (Finset.Icc (qh x.1.1 x.2.1) (q - qt x.1.2 x.2.2)).finite_toSet.biUnion fun q₁ _ => ?_
        exact ((ih x.1.2 x.2.2).2 (q - q₁)).image _
      refine hBigFin.subset fun l hl => ?_
      rcases hl with ⟨hl, hd, hm, hq, hnz⟩
      cases l with
      | nil => simp at hl
      | cons x lt =>
        simp only [List.map_cons, List.cons.injEq] at hl
        rcases hl with ⟨hxa, hlt⟩
        rw [List.map_cons, List.sum_cons] at hd hm hq
        have hmemP : ((x.2.1, (lt.map fun y => y.2.1).sum),
            (x.2.2.1, (lt.map fun y => y.2.2.1).sum)) ∈ (P : Set _) :=
          Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hd,
            Finset.HasAntidiagonal.mem_antidiagonal.mpr hm⟩
        have hle1 : qh x.2.1 x.2.2.1 ≤ x.2.2.2 := by
          apply hqh
          have hx := hnz x (List.mem_cons_self ..)
          rwa [hxa] at hx
        have hle2 : qt (lt.map fun y => y.2.1).sum (lt.map fun y => y.2.2.1).sum ≤
            (lt.map fun y => y.2.2.2).sum :=
          hqt _ _ lt hlt rfl rfl (fun y hy => hnz y (List.mem_cons_of_mem _ hy))
        have hq₁mem : x.2.2.2 ∈ (Finset.Icc (qh x.2.1 x.2.2.1)
            (q - qt (lt.map fun y => y.2.1).sum (lt.map fun y => y.2.2.1).sum) : Set ℤ) := by
          show x.2.2.2 ∈ Finset.Icc _ _
          rw [Finset.mem_Icc]
          omega
        refine Set.mem_biUnion hmemP (Set.mem_biUnion hq₁mem ⟨lt, ⟨hlt, rfl, rfl, by omega,
          fun y hy => hnz y (List.mem_cons_of_mem _ hy)⟩, ?_⟩)
        rcases x with ⟨x1, x21, x221, x222⟩
        dsimp only at hxa ⊢
        rw [hxa]

/-- Signed factor-list expansion of a coefficient of an ordered product `(L.map u).prod` at an
odd-squarefree bulk monomial `m`. -/
theorem listProd_coeff_eq_finsum_factorLists
    {D K : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K]
    (p : K → ZMod 2) (deg : K → ℤ) (hdeg : ∀ i, Odd (deg i) ↔ p i = 1)
    (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (u : K → 𝒮(p, e, LaurentSeries ℂ))
    (L : List K) :
    ∀ (d₂ : D) (m : K →₀ ℕ), OddSquarefree p m → ∀ (q : ℤ),
      ((((L.map u).prod).coeff d₂).coeff m).coeff q =
        ∑ᶠ l : List (K × (D × (K →₀ ℕ) × ℤ)),
          if (l.map Prod.fst = L ∧
              (l.map fun x => x.2.1).sum = d₂ ∧
              (l.map fun x => x.2.2.1).sum = m ∧
              (l.map fun x => x.2.2.2).sum = q ∧
              ∀ x ∈ l, (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0)
          then ((bulkKoszulSign deg (l.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
            (l.map fun x => (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2).prod
          else 0 := by
  classical
  have hmultiset_flatMap : ∀ (lt : List (K × (D × (K →₀ ℕ) × ℤ))),
      ((lt.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)) : Multiset K) =
        (lt.map fun x : K × (D × (K →₀ ℕ) × ℤ) => x.2.2.1).sum.toMultiset := by
    intro lt
    induction lt with
    | nil => simp
    | cons x lt ih =>
      rw [List.flatMap_cons, ← Multiset.coe_add, Multiset.sort_eq, ih,
        List.map_cons, List.sum_cons, Finsupp.toMultiset_add]
  have hcross_eq : ∀ (m₁ m₂ : K →₀ ℕ) (lt : List (K × (D × (K →₀ ℕ) × ℤ))),
      (lt.map fun x => x.2.2.1).sum = m₂ →
      monomialCrossCount deg (m₁.toMultiset.sort (· ≤ ·))
          (lt.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)) =
        koszulExponent p m₁ m₂ := by
    intro m₁ m₂ lt hlt
    have hmEq : ((lt.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)) : Multiset K) =
        ((m₂.toMultiset.sort (· ≤ ·)) : Multiset K) := by
      rw [hmultiset_flatMap, hlt, Multiset.sort_eq]
    have hmc : monomialCrossCount deg (m₁.toMultiset.sort (· ≤ ·))
        (lt.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)) =
        monomialCrossCount deg (m₁.toMultiset.sort (· ≤ ·)) (m₂.toMultiset.sort (· ≤ ·)) := by
      rw [monomialCrossCount_def, monomialCrossCount_def]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      rw [← Multiset.coe_countP, ← Multiset.coe_countP, hmEq]
    rw [hmc, bulkCrossList_sort_eq, bulkCrossExp_def, TauCeti.koszulExponent_apply]
    simp only [Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hc : Odd (deg j) ∧ Odd (deg k) ∧ k < j
    · have hc' : k < j ∧ p j = 1 ∧ p k = 1 :=
        ⟨hc.2.2, (hdeg j).mp hc.1, (hdeg k).mp hc.2.1⟩
      rw [ite_eq_left hc, ite_eq_left hc', mul_comm]
    · have hc' : ¬ (k < j ∧ p j = 1 ∧ p k = 1) := fun h =>
        hc ⟨(hdeg j).mpr h.2.1, (hdeg k).mpr h.2.2, h.1⟩
      rw [ite_eq_right hc, ite_eq_right hc', mul_zero]
  have hHsum (s : Finset ((K →₀ ℕ) × (K →₀ ℕ))) (g : ((K →₀ ℕ) × (K →₀ ℕ)) → LaurentSeries ℂ)
      (q : ℤ) :
      (∑ i ∈ s, g i).coeff q = ∑ i ∈ s, (g i).coeff q := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, HahnSeries.coeff_add, ih]
  have hHsumD (s : Finset (D × D)) (g : (D × D) → LaurentSeries ℂ)
      (q : ℤ) :
      (∑ i ∈ s, g i).coeff q = ∑ i ∈ s, (g i).coeff q := by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, HahnSeries.coeff_add, ih]
  have hzsmul_coeff (n : ℕ) (x : LaurentSeries ℂ) (q : ℤ) :
      ((((-1 : ℤˣ) ^ n) • x).coeff q) = (((-1 : ℤ) ^ n : ℤ) : ℂ) * x.coeff q := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_smul, Units.neg_smul, one_smul, smul_neg, HahnSeries.coeff_neg, ih,
        pow_succ, Int.cast_mul, Int.cast_neg, Int.cast_one]
      ring
  induction L with
  | nil =>
    intro d₂ m _ q
    rw [List.map_nil, List.prod_nil]
    rw [finsum_eq_single _ [] fun l hl => ?_]
    · simp only [List.map_nil, List.sum_nil, List.prod_nil,
        List.not_mem_nil, false_implies, implies_true, and_true, true_and]
      rw [List.flatMap_nil]
      have hsign0 : bulkKoszulSign deg ([] : List K).get = 1 :=
        bulkKoszulSign_empty deg _
      rw [hsign0, Int.cast_one, mul_one]
      by_cases hdmq : d₂ = 0 ∧ m = 0 ∧ q = 0
      · rcases hdmq with ⟨rfl, rfl, rfl⟩
        rw [NovikovSeries.coeff_one, ite_eq_left rfl, SuperMvPowerSeries.coeff_one,
          ite_eq_left rfl, HahnSeries.coeff_one, ite_eq_left rfl, ite_eq_left ⟨rfl, rfl, rfl⟩]
      · rw [ite_eq_right (fun h => hdmq ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩)]
        by_cases hd : d₂ = 0
        · subst hd
          by_cases hm : m = 0
          · subst hm
            have hq : q ≠ 0 := fun hq => hdmq ⟨rfl, rfl, hq⟩
            rw [NovikovSeries.coeff_one, ite_eq_left rfl, SuperMvPowerSeries.coeff_one,
              ite_eq_left rfl, HahnSeries.coeff_one, ite_eq_right hq]
          · rw [NovikovSeries.coeff_one, ite_eq_left rfl, SuperMvPowerSeries.coeff_one,
              ite_eq_right hm, HahnSeries.coeff_zero]
        · rw [NovikovSeries.coeff_one, ite_eq_right hd, SuperMvPowerSeries.coeff_zero,
            HahnSeries.coeff_zero]
    · rw [ite_eq_right]
      intro h
      exact hl (List.map_eq_nil_iff.mp h.1)
  | cons a L' ih =>
    intro d₂ m hm q
    rw [List.map_cons, List.prod_cons]
    let Sd : Finset (D × D) := (finite_add_eq_of_energy hp hfin d₂).toFinset
    have hSd : ∀ dq, dq ∈ Sd ↔ dq.1 + dq.2 = d₂ := fun dq => Set.Finite.mem_toFinset _
    rw [novikovSuper_coeff_mul (u a) ((L'.map u).prod) d₂ Sd hSd hm, hHsumD]
    have hstep1 : ∀ dq ∈ Sd,
        ((∑ mq ∈ Finset.HasAntidiagonal.antidiagonal m,
            ((-1 : ℤˣ) ^ koszulExponent p mq.1 mq.2) •
              (((u a).coeff dq.1).coeff mq.1 * (((L'.map u).prod).coeff dq.2).coeff mq.2)).coeff q) =
        ∑ mq ∈ Finset.HasAntidiagonal.antidiagonal m,
          (((-1 : ℤ) ^ koszulExponent p mq.1 mq.2 : ℤ) : ℂ) *
            ((((u a).coeff dq.1).coeff mq.1 * (((L'.map u).prod).coeff dq.2).coeff mq.2).coeff q) := by
      intro dq _
      rw [hHsum]
      exact Finset.sum_congr rfl fun mq _ => hzsmul_coeff _ _ q
    rw [Finset.sum_congr rfl hstep1]
    -- Set up the finite bounds for the convolution in `q`.
    let qh (dh : D) (mh : K →₀ ℕ) : ℤ :=
      if hne : (((u a).coeff dh).coeff mh).support.Nonempty then
        (((u a).coeff dh).coeff mh).isPWO_support.isWF.min hne
      else 0
    have hqh : ∀ (dh : D) (mh : K →₀ ℕ) (k : ℤ),
        (((u a).coeff dh).coeff mh).coeff k ≠ 0 → qh dh mh ≤ k := by
      intro dh mh k hk
      have hmem : k ∈ (((u a).coeff dh).coeff mh).support :=
        (HahnSeries.mem_support _ _).mpr hk
      have hne : (((u a).coeff dh).coeff mh).support.Nonempty := ⟨k, hmem⟩
      dsimp only [qh]
      rw [dif_pos hne]
      exact Set.IsWF.min_le _ hne hmem
    let qt (dt : D) (mt : K →₀ ℕ) : ℤ :=
      Classical.choose (factorLists_bounded_and_finite p e hp hfin u L' dt mt).1
    have hqt : ∀ (dt : D) (mt : K →₀ ℕ) (lt : List (K × (D × (K →₀ ℕ) × ℤ))),
        lt.map Prod.fst = L' →
        (lt.map fun x => x.2.1).sum = dt →
        (lt.map fun x => x.2.2.1).sum = mt →
        (∀ x ∈ lt, (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0) →
        qt dt mt ≤ (lt.map fun x => x.2.2.2).sum :=
      fun dt mt => Classical.choose_spec (factorLists_bounded_and_finite p e hp hfin u L' dt mt).1
    let TailSet (dt : D) (mt : K →₀ ℕ) (q₂ : ℤ) : Set (List (K × (D × (K →₀ ℕ) × ℤ))) :=
      {lt | lt.map Prod.fst = L' ∧
        (lt.map fun y => y.2.1).sum = dt ∧
        (lt.map fun y => y.2.2.1).sum = mt ∧
        (lt.map fun y => y.2.2.2).sum = q₂ ∧
        ∀ y ∈ lt, (((u y.1).coeff y.2.1).coeff y.2.2.1).coeff y.2.2.2 ≠ 0}
    let TailFin (dt : D) (mt : K →₀ ℕ) (q₂ : ℤ) : Finset (List (K × (D × (K →₀ ℕ) × ℤ))) :=
      ((factorLists_bounded_and_finite p e hp hfin u L' dt mt).2 q₂).toFinset
    let term (l : List (K × (D × (K →₀ ℕ) × ℤ))) : ℂ :=
      ((bulkKoszulSign deg (l.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
        (l.map fun x => (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2).prod
    have hconv : ∀ dq ∈ Sd, ∀ mq ∈ Finset.HasAntidiagonal.antidiagonal m,
        (((-1 : ℤ) ^ koszulExponent p mq.1 mq.2 : ℤ) : ℂ) *
          ((((u a).coeff dq.1).coeff mq.1 * (((L'.map u).prod).coeff dq.2).coeff mq.2).coeff q) =
        ∑ q₁ ∈ Finset.Icc (qh dq.1 mq.1) (q - qt dq.2 mq.2),
          ∑ lt ∈ TailFin dq.2 mq.2 (q - q₁),
            if (((u a).coeff dq.1).coeff mq.1).coeff q₁ ≠ 0 then
              term ((a, (dq.1, mq.1, q₁)) :: lt)
            else 0 := by
      intro dq _ mq hmq
      have hmq2_odd : OddSquarefree p mq.2 := by
        rw [oddSquarefree_iff] at hm ⊢
        intro i hi
        have hle : mq.2 i ≤ m i := by
          rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hmq, Finsupp.add_apply]
          exact Nat.le_add_left _ _
        exact hle.trans (hm i hi)
      let head := ((u a).coeff dq.1).coeff mq.1
      let tail := (((L'.map u).prod).coeff dq.2).coeff mq.2
      have hHmul : (head * tail).coeff q =
          ∑ q₁ ∈ Finset.Icc (qh dq.1 mq.1) (q - qt dq.2 mq.2),
            head.coeff q₁ * tail.coeff (q - q₁) := by
        rw [HahnSeries.coeff_mul]
        let Iset := Finset.Icc (qh dq.1 mq.1) (q - qt dq.2 mq.2)
        have hinj : ∀ x ∈ Iset, ∀ y ∈ Iset,
            ((x, q - x) : ℤ × ℤ) = (y, q - y) → x = y := fun _ _ _ _ h => congrArg Prod.fst h
        rw [← Finset.sum_image (f := fun ij : ℤ × ℤ => head.coeff ij.1 * tail.coeff ij.2) hinj]
        refine Finset.sum_subset (fun ij hij => ?_) (fun ij hij hnot => ?_)
        · obtain ⟨h1, h2, hadd⟩ := Finset.mem_antidiagonal.mp hij
          have h1' : head.coeff ij.1 ≠ 0 := (HahnSeries.mem_support _ _).mp h1
          have h2' : tail.coeff ij.2 ≠ 0 := (HahnSeries.mem_support _ _).mp h2
          have hle1 : qh dq.1 mq.1 ≤ ij.1 := hqh dq.1 mq.1 ij.1 h1'
          rw [ih dq.2 mq.2 hmq2_odd ij.2] at h2'
          have hex : ∃ lt, lt ∈ TailSet dq.2 mq.2 ij.2 := by
            by_contra hall
            push Not at hall
            have h0 : ∀ lt, (if (lt.map Prod.fst = L' ∧
                (lt.map fun y => y.2.1).sum = dq.2 ∧
                (lt.map fun y => y.2.2.1).sum = mq.2 ∧
                (lt.map fun y => y.2.2.2).sum = ij.2 ∧
                ∀ y ∈ lt, (((u y.1).coeff y.2.1).coeff y.2.2.1).coeff y.2.2.2 ≠ 0)
              then term lt else 0) = 0 :=
              fun lt => ite_eq_right (fun h => hall lt h)
            exact h2' (by rw [finsum_congr h0, finsum_zero])
          obtain ⟨lt, hltmem⟩ := hex
          have hle2 : qt dq.2 mq.2 ≤ ij.2 := by
            rw [← hltmem.2.2.2.1]
            exact hqt dq.2 mq.2 lt hltmem.1 hltmem.2.1 hltmem.2.2.1 hltmem.2.2.2.2
          refine Finset.mem_image.mpr ⟨ij.1, Finset.mem_Icc.mpr ⟨hle1, by omega⟩, ?_⟩
          exact Prod.ext rfl (by omega)
        · obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hij
          by_cases h1 : head.coeff q₁ = 0
          · rw [h1, zero_mul]
          · by_cases h2 : tail.coeff (q - q₁) = 0
            · rw [h2, mul_zero]
            · exfalso
              exact hnot (Finset.mem_antidiagonal.mpr
                ⟨(HahnSeries.mem_support _ _).mpr h1,
                 (HahnSeries.mem_support _ _).mpr h2, by omega⟩)
      rw [hHmul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      have htail_eq : tail.coeff (q - q₁) =
          ∑ lt ∈ TailFin dq.2 mq.2 (q - q₁), term lt := by
        rw [ih dq.2 mq.2 hmq2_odd (q - q₁)]
        rw [finsum_eq_sum_of_support_subset _ (s := TailFin dq.2 mq.2 (q - q₁)) fun lt hlt => ?_]
        · refine Finset.sum_congr rfl fun lt hlt => ?_
          have hmem : lt ∈ TailSet dq.2 mq.2 (q - q₁) := (Set.Finite.mem_toFinset _).mp hlt
          exact ite_eq_left hmem
        · refine (Set.Finite.mem_toFinset _).mpr ?_
          by_contra hnot
          exact hlt (ite_eq_right hnot)
      rw [htail_eq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lt hlt => ?_
      have hltmem : lt ∈ TailSet dq.2 mq.2 (q - q₁) := (Set.Finite.mem_toFinset _).mp hlt
      by_cases h1 : head.coeff q₁ = 0
      · rw [ite_eq_right (show ¬ head.coeff q₁ ≠ 0 from not_not.mpr h1), h1, zero_mul, mul_zero]
      · rw [ite_eq_left h1]
        dsimp only [term]
        rw [List.flatMap_cons, List.map_cons, List.prod_cons]
        have hsign : bulkKoszulSign deg
            ((mq.1.toMultiset.sort (· ≤ ·) ++
              lt.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)).get) =
            (-1 : ℤ) ^ koszulExponent p mq.1 mq.2 *
              bulkKoszulSign deg (lt.flatMap fun x => x.2.2.1.toMultiset.sort (· ≤ ·)).get := by
          rw [bulkKoszulSign_append_sorted deg (Multiset.pairwise_sort _ _),
            hcross_eq mq.1 mq.2 lt hltmem.2.2.1]
        rw [hsign, Int.cast_mul]
        dsimp only [head]
        ring
    have h4 : ∑ dq ∈ Sd, ∑ mq ∈ Finset.HasAntidiagonal.antidiagonal m,
        (((-1 : ℤ) ^ koszulExponent p mq.1 mq.2 : ℤ) : ℂ) *
          ((((u a).coeff dq.1).coeff mq.1 * (((L'.map u).prod).coeff dq.2).coeff mq.2).coeff q) =
        ∑ dq ∈ Sd, ∑ mq ∈ Finset.HasAntidiagonal.antidiagonal m,
          ∑ q₁ ∈ Finset.Icc (qh dq.1 mq.1) (q - qt dq.2 mq.2),
            ∑ lt ∈ TailFin dq.2 mq.2 (q - q₁),
              if (((u a).coeff dq.1).coeff mq.1).coeff q₁ ≠ 0 then
                term ((a, (dq.1, mq.1, q₁)) :: lt)
              else 0 :=
      Finset.sum_congr rfl fun dq hdq =>
        Finset.sum_congr rfl fun mq hmq => hconv dq hdq mq hmq
    rw [h4]
    let BigIdx :=
      Sd.sigma fun dq =>
        (Finset.HasAntidiagonal.antidiagonal m).sigma fun mq =>
          (Finset.Icc (qh dq.1 mq.1) (q - qt dq.2 mq.2)).sigma fun q₁ =>
            TailFin dq.2 mq.2 (q - q₁)
    have hflat : (∑ dq ∈ Sd, ∑ mq ∈ Finset.HasAntidiagonal.antidiagonal m,
          ∑ q₁ ∈ Finset.Icc (qh dq.1 mq.1) (q - qt dq.2 mq.2),
            ∑ lt ∈ TailFin dq.2 mq.2 (q - q₁),
              if (((u a).coeff dq.1).coeff mq.1).coeff q₁ ≠ 0 then
                term ((a, (dq.1, mq.1, q₁)) :: lt)
              else 0) =
        ∑ z ∈ BigIdx.filter (fun z => (((u a).coeff z.1.1).coeff z.2.1.1).coeff z.2.2.1 ≠ 0),
          term ((a, (z.1.1, z.2.1.1, z.2.2.1)) :: z.2.2.2) := by
      rw [Finset.sum_filter]
      simp only [BigIdx, Finset.sum_sigma]
    rw [hflat]
    let FullSet : Set (List (K × (D × (K →₀ ℕ) × ℤ))) :=
      {l | l.map Prod.fst = a :: L' ∧
        (l.map fun x => x.2.1).sum = d₂ ∧
        (l.map fun x => x.2.2.1).sum = m ∧
        (l.map fun x => x.2.2.2).sum = q ∧
        ∀ x ∈ l, (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0}
    let FullFin : Finset (List (K × (D × (K →₀ ℕ) × ℤ))) :=
      ((factorLists_bounded_and_finite p e hp hfin u (a :: L') d₂ m).2 q).toFinset
    have hRHS : (∑ᶠ l : List (K × (D × (K →₀ ℕ) × ℤ)),
        if (l.map Prod.fst = a :: L' ∧
            (l.map fun x => x.2.1).sum = d₂ ∧
            (l.map fun x => x.2.2.1).sum = m ∧
            (l.map fun x => x.2.2.2).sum = q ∧
            ∀ x ∈ l, (((u x.1).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0)
        then term l else 0) = ∑ l ∈ FullFin, term l := by
      rw [finsum_eq_sum_of_support_subset _ (s := FullFin) fun l hl => ?_]
      · refine Finset.sum_congr rfl fun l hl => ?_
        exact ite_eq_left ((Set.Finite.mem_toFinset _).mp hl)
      · refine (Set.Finite.mem_toFinset _).mpr ?_
        by_contra hnot
        exact hl (ite_eq_right hnot)
    rw [hRHS]
    refine Finset.sum_nbij (fun z => (a, (z.1.1, z.2.1.1, z.2.2.1)) :: z.2.2.2)
      (fun z hz => ?_) (fun z₁ hz₁ z₂ hz₂ heq => ?_) (fun l hl => ?_) (fun _ _ => rfl)
    · obtain ⟨hzB, hnz1⟩ := Finset.mem_filter.mp hz
      obtain ⟨hdq, hmq, hq₁, hlt⟩ := by
        simpa [BigIdx, Finset.mem_sigma] using hzB
      have hdq' : z.1.1 + z.1.2 = d₂ := (hSd _).mp hdq
      have hmq' : z.2.1.1 + z.2.1.2 = m := hmq
      have hlt' : z.2.2.2 ∈ TailSet z.1.2 z.2.1.2 (q - z.2.2.1) :=
        (Set.Finite.mem_toFinset _).mp hlt
      refine (Set.Finite.mem_toFinset _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [hlt'.1]
      · simp [hlt'.2.1, hdq']
      · simp [hlt'.2.2.1, hmq']
      · simp [hlt'.2.2.2.1]
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hnz1
        · exact hlt'.2.2.2.2 x hx'
    · obtain ⟨hz₁B, -⟩ := Finset.mem_filter.mp hz₁
      obtain ⟨hz₂B, -⟩ := Finset.mem_filter.mp hz₂
      obtain ⟨-, -, -, hlt₁⟩ := by simpa [BigIdx, Finset.mem_sigma] using hz₁B
      obtain ⟨-, -, -, hlt₂⟩ := by simpa [BigIdx, Finset.mem_sigma] using hz₂B
      have hlt₁' : z₁.2.2.2 ∈ TailSet z₁.1.2 z₁.2.1.2 (q - z₁.2.2.1) :=
        (Set.Finite.mem_toFinset _).mp hlt₁
      have hlt₂' : z₂.2.2.2 ∈ TailSet z₂.1.2 z₂.2.1.2 (q - z₂.2.2.1) :=
        (Set.Finite.mem_toFinset _).mp hlt₂
      simp only [List.cons.injEq, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨-, hd1, hm1, hq1⟩, hlt_eq⟩
      rcases z₁ with ⟨⟨d1, d2⟩, ⟨m1, m2⟩, q1, lt1⟩
      rcases z₂ with ⟨⟨d1', d2'⟩, ⟨m1', m2'⟩, q1', lt2⟩
      dsimp only at hd1 hm1 hq1 hlt_eq hlt₁' hlt₂'
      subst hd1 hm1 hq1 hlt_eq
      have hd2 : d2 = d2' := hlt₁'.2.1.symm.trans hlt₂'.2.1
      have hm2 : m2 = m2' := hlt₁'.2.2.1.symm.trans hlt₂'.2.2.1
      subst hd2 hm2
      rfl
    · have hl' : l ∈ FullSet := (Set.Finite.mem_toFinset _).mp hl
      rcases hl' with ⟨hL, hd, hm', hq', hnz⟩
      cases l with
      | nil => simp at hL
      | cons x lt =>
        simp only [List.map_cons, List.cons.injEq] at hL
        rcases hL with ⟨hxa, hltL⟩
        rw [List.map_cons, List.sum_cons] at hd hm' hq'
        have hnzx : (((u a).coeff x.2.1).coeff x.2.2.1).coeff x.2.2.2 ≠ 0 := by
          have hx := hnz x (List.mem_cons_self ..)
          rwa [hxa] at hx
        have hle1 : qh x.2.1 x.2.2.1 ≤ x.2.2.2 := hqh x.2.1 x.2.2.1 x.2.2.2 hnzx
        have hle2 : qt (lt.map fun y => y.2.1).sum (lt.map fun y => y.2.2.1).sum ≤
            (lt.map fun y => y.2.2.2).sum :=
          hqt _ _ lt hltL rfl rfl (fun y hy => hnz y (List.mem_cons_of_mem _ hy))
        refine ⟨⟨(x.2.1, (lt.map fun y => y.2.1).sum),
          (x.2.2.1, (lt.map fun y => y.2.2.1).sum), x.2.2.2, lt⟩, ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨?_, hnzx⟩
          simp only [BigIdx, Finset.mem_sigma]
          refine ⟨(hSd _).mpr hd, Finset.HasAntidiagonal.mem_antidiagonal.mpr hm',
            Finset.mem_Icc.mpr ⟨hle1, by omega⟩, (Set.Finite.mem_toFinset _).mpr
              ⟨hltL, rfl, rfl, by omega, fun y hy => hnz y (List.mem_cons_of_mem _ hy)⟩⟩
        · rcases x with ⟨x1, x21, x221, x222⟩
          dsimp only at hxa ⊢
          rw [hxa]

end HodgeAtoms
