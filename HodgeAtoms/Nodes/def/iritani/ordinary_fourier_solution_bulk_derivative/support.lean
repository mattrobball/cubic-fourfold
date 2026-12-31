module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.Multilinear.Basic

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- A nonzero basis coordinate of a homogeneous degree forces the
corresponding homogeneous component to be nonzero. -/
theorem bulkRepr_ne_zero_component_ne_zero
    (Y : SmoothProjectiveComplexVariety)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ c, b t = DirectSum.of _ (deg t) c)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (i : Fin N)
    (hi : (b.repr x) i ≠ 0) :
    x (deg i) ≠ 0 := by
  by_contra hcomp
  have hsum : x = ∑ j ∈ (b.repr x).support, ((b.repr x) j) • (b j) := by
    conv_lhs => rw [← b.sum_repr x]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => by
      have hj0 : (b.repr x) j = 0 := Finsupp.notMem_support_iff.mp hj
      simp [hj0])).symm
  have hcomp_sum : x (deg i) =
      ∑ j ∈ (b.repr x).support, ((b.repr x) j) • ((b j) (deg i)) := by
    conv_lhs => rw [hsum]
    rw [DFinsupp.finsetSum_apply]
    exact Finset.sum_congr rfl fun j _ => DFinsupp.smul_apply _ _ _
  rw [hcomp] at hcomp_sum
  have hfilter : (∑ j ∈ (b.repr x).support, ((b.repr x) j) • ((b j) (deg i))) =
      ∑ j ∈ (b.repr x).support.filter (fun j => deg j = deg i),
        ((b.repr x) j) • ((b j) (deg i)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : deg j = deg i
    · simp [hj]
    · have hcomp0 : (b j) (deg i) = 0 := by
        obtain ⟨c, hc⟩ := hb j
        rw [hc]
        simp [DirectSum.of_apply, hj]
      simp [hj, hcomp0]
  rw [hfilter] at hcomp_sum
  have hof : ∀ j ∈ (b.repr x).support.filter (fun j => deg j = deg i),
      DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg i) ((b j) (deg i)) = b j := by
    intro j hjmem
    have hj : deg j = deg i := (Finset.mem_filter.mp hjmem).2
    obtain ⟨c, hc⟩ := hb j
    apply DFinsupp.ext
    intro r
    by_cases hr : r = deg i
    · subst hr
      simp [DirectSum.of_apply]
    · have hcomp0 : (b j) r = 0 := by
        rw [hc]
        simp [DirectSum.of_apply, show deg j ≠ r from fun h => hr (hj ▸ h.symm)]
      have h1 : (DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg i) ((b j) (deg i))) r = 0 := by
        rw [DirectSum.of_apply]
        exact dif_neg (fun h => hr h.symm)
      rw [h1, hcomp0]
  have h0 : ∑ j ∈ (b.repr x).support.filter (fun j => deg j = deg i),
      ((b.repr x) j) • (b j) = 0 := by
    have h := congrArg
      (DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg i)) hcomp_sum.symm
    simp only [map_zero, map_sum, DirectSum.of_smul] at h
    rw [← h]
    exact Finset.sum_congr rfl fun j hjmem => by rw [hof j hjmem]
  exact hi ((linearIndependent_iff'.mp b.linearIndependent) _ _ h0 i
    (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hi, rfl⟩))

/-- The correlator vanishes at a zero insertion in the second position. -/
theorem bulkCor_cons_zero_eq_zero
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (dd : effectiveNumericalCurveClasses Y.structureMap) (k : ℕ)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (rest : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) :
    cor dd k (x :: 0 :: rest) = 0 := by
  obtain ⟨M, hM⟩ := hIn.2.1 dd k (rest.length + 2)
  set xs : Fin (rest.length + 2) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    Fin.cons x (Fin.cons 0 (fun t : Fin rest.length => rest[t.1]'t.isLt)) with hxs
  have hofFn : List.ofFn xs = x :: 0 :: rest := by
    rw [hxs]
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    congr 1
    congr 1
    exact List.ofFn_getElem
  have hxs1 : xs 1 = 0 := by simp [hxs]
  have hupd : Function.update xs 1 0 = xs := by
    funext j
    by_cases hj : j = 1
    · subst hj
      simp [Function.update, hxs1]
    · simp [Function.update, hj]
  have hMx := hM xs
  rw [hofFn] at hMx
  rw [← hMx, ← hupd]
  exact MultilinearMap.map_update_zero M xs 1

/-- The quantum product coefficient vanishes when its second class is zero. -/
theorem bulkProdOrd_eq_zero_of_right_zero
    (Y : SmoothProjectiveComplexVariety)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (xOdd : Bool)
    (dd : effectiveNumericalCurveClasses Y.structureMap) (mm : Fin N →₀ ℕ) :
    bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor x xOdd 0 dd mm = 0 := by
  have hdesc : descendantBulkCoefficient (fun t => decide (deg t % 2 = 1)) mm
      (fun word => cor dd 0 (x :: (gradedSign
          (fun k => Odd k ∧ Odd (TauCeti.oddDegree
            (fun t => if decide (deg t % 2 = 1) then (1 : ZMod 2) else 0) mm))
          (0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ::
        word.map (⇑b)))) = 0 := by
    refine descendantBulkCoefficient_eq_zero_of_forall_evaluate_eq_zero _ _ _ fun word _ => ?_
    have h0 : (gradedSign
        (fun k => Odd k ∧ Odd (TauCeti.oddDegree
          (fun t => if decide (deg t % 2 = 1) then (1 : ZMod 2) else 0) mm))
        (0 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)) = 0 := map_zero _
    rw [h0]
    exact bulkCor_cons_zero_eq_zero Y B cor hIn dd 0 x (word.map (⇑b))
  rw [bulkProdOrd_def, hdesc]
  simp

/-- Lists of bounded length over a finite type form a finite set. -/
theorem bulkLists_finite_of_length_le {α : Type*} [Finite α] :
    ∀ Bnd : ℕ, {l : List α | l.length ≤ Bnd}.Finite := by
  intro Bnd
  induction Bnd with
  | zero =>
    refine Set.Finite.subset (Set.finite_singleton ([] : List α)) ?_
    intro l hl
    simp only [Set.mem_setOf_eq] at hl
    have : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    rw [this]
    rfl
  | succ Bnd ih =>
    have hfin : (Set.univ ×ˢ {l : List α | l.length ≤ Bnd}).Finite :=
      Set.Finite.prod (Set.toFinite (Set.univ : Set α)) ih
    refine Set.Finite.subset ((Set.finite_singleton ([] : List α)).union
      (hfin.image (fun p : α × List α => p.1 :: p.2))) ?_
    intro l hl
    simp only [Set.mem_setOf_eq] at hl
    cases l with
    | nil =>
      exact Set.mem_union_left _ rfl
    | cons a l' =>
      refine Set.mem_union_right _ ⟨(a, l'), ⟨Set.mem_univ a, ?_⟩, rfl⟩
      simp only [List.length_cons] at hl
      show l'.length ≤ Bnd
      omega

/-- A finite list of elements of a submonoid sums into the submonoid. -/
theorem bulkListSum_mem_of_mem {L J : Type*} [AddCommGroup L] [LinearOrder J]
    (A : AddSubmonoid (L × (J →₀ ℕ))) :
    ∀ l : List (L × (J →₀ ℕ)), (∀ y ∈ l, y ∈ A) → l.sum ∈ A := by
  intro l
  induction l with
  | nil =>
    intro _
    exact A.zero_mem
  | cons x xs ih =>
    intro hl
    rw [List.sum_cons]
    exact A.add_mem (hl x (by simp)) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

/-- Factor analysis of a nonzero star-product summand. -/
theorem bulkStarTauV_term_factors
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hτ00 : τ 0 0 = 0)
    (a : J) (l : L) (m : J →₀ ℕ)
    (s : effectiveNumericalCurveClasses Y.structureMap × (L × (J →₀ ℕ)) ×
      (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N × ℕ)
    (hterm : (if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
          (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
        (character s.1 * bulkStarCoeff theta a deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
          ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map fun p => (b.repr (τ p.1.1 p.1.2)) p.2).prod *
          (((fourierLeftBulkCoefficient theta a s.2.2.1.2 : ℤ) : ℂ) *
            (b.repr (τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1))) s.2.2.2.2.2.1)) •
          Polynomial.monomial s.2.2.2.2.2.2
            (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
              (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
              ((v s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1
              s.2.2.2.2.1)
      else 0) ≠ 0) :
    ((exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
      (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length) ∧
    s.2.1 ∈ A ∧ (s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1) ∈ A ∧
    (∀ y ∈ s.2.2.2.1, y ∈ A ∧ y ≠ 0) ∧
    ((v s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) ≠ 0 ∧
    (b.repr (τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1))) s.2.2.2.2.2.1 ≠ 0 ∧
    (∀ p ∈ s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)), (b.repr (τ p.1.1 p.1.2)) p.2 ≠ 0) ∧
    (l, m + Finsupp.single a 1) ∈ A := by
  by_cases hguard : (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
      (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length
  · rw [if_pos hguard] at hterm
    have hscalar : (character s.1 * bulkStarCoeff theta a deg s.2.1 s.2.2.1 s.2.2.2.1
          s.2.2.2.2.1 *
        ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map fun p => (b.repr (τ p.1.1 p.1.2)) p.2).prod *
        (((fourierLeftBulkCoefficient theta a s.2.2.1.2 : ℤ) : ℂ) *
          (b.repr (τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1))) s.2.2.2.2.2.1)) ≠ 0 :=
      fun h0 => hterm (by simp [h0])
    have hprodOrd : bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
          (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
          ((v s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1
          s.2.2.2.2.1 ≠ 0 :=
      fun h0 => hterm (by simp [h0])
    have hΨ : ((v s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) ≠ 0 :=
      fun h0 => hprodOrd (by
        rw [h0]
        exact bulkProdOrd_eq_zero_of_right_zero Y b deg B cor hIn _ _ s.1 _)
    have hτ'0 : (((fourierLeftBulkCoefficient theta a s.2.2.1.2 : ℤ) : ℂ) *
        (b.repr (τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1))) s.2.2.2.2.2.1) ≠ 0 :=
      (mul_ne_zero_iff.mp hscalar).2
    have hfam0 : ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
        fun p => (b.repr (τ p.1.1 p.1.2)) p.2).prod ≠ 0 :=
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hscalar).1).2
    have hreprφ : (b.repr (τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1)))
        s.2.2.2.2.2.1 ≠ 0 := (mul_ne_zero_iff.mp hτ'0).2
    have hψA : s.2.1 ∈ A := by
      by_contra hnot
      exact hΨ (by simp [hvsupp s.2.1.1 s.2.1.2 hnot])
    have hφeA : (s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1) ∈ A := by
      by_contra hnot
      exact hreprφ (by simp [hτsupp s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1) hnot])
    have hΛrepr : ∀ p ∈ s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)), (b.repr (τ p.1.1 p.1.2)) p.2 ≠ 0 := by
      intro p hp h0eq
      apply hfam0
      exact List.prod_eq_zero (h0eq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
    have hΛA : ∀ y ∈ s.2.2.2.1, y ∈ A ∧ y ≠ 0 := by
      intro y hy
      obtain ⟨idx, hidx, hyidx⟩ := List.mem_iff_getElem.mp hy
      have hlenzip : idx < (s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).length := by
        rw [List.length_zip]
        exact lt_min hidx (hguard.2.symm ▸ hidx)
      have hrepr := hΛrepr ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)))[idx]'hlenzip) (List.getElem_mem hlenzip)
      rw [List.getElem_zip, hyidx] at hrepr
      have hrepr' : (b.repr (τ y.1 y.2)) ((s.2.2.2.2.1.toMultiset.sort (· ≤ ·))[idx]'((hguard.2.symm) ▸ hidx)) ≠ 0 := hrepr
      constructor
      · by_contra hnot
        exact hrepr' (by simp [hτsupp y.1 y.2 hnot])
      · intro hy0
        apply hrepr'
        rw [hy0]
        show (b.repr (τ 0 0)) _ = 0
        rw [hτ00]
        simp
    have hmem : (l, m + Finsupp.single a 1) ∈ A := by
      have hsum_e : (exponent s.1, 0) + s.2.1 +
            (s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1) + s.2.2.2.1.sum =
          (l, m + Finsupp.single a 1) := by
        apply Prod.ext
        · show (exponent s.1, 0).1 + s.2.1.1 + (s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1).1 +
              s.2.2.2.1.sum.1 = l
          exact congrArg Prod.fst hguard.1
        · ext j
          have hj : s.2.1.2 j + s.2.2.1.2 j + s.2.2.2.1.sum.2 j = m j := by
            have h := DFunLike.congr_fun (congrArg Prod.snd hguard.1) j
            simpa using h
          simp only [Prod.snd_add, Prod.snd_zero, Finsupp.add_apply, Finsupp.zero_apply,
            Finsupp.single_apply, zero_add]
          by_cases hja : a = j <;> simp [hja] <;> omega
      have hmemsum : (exponent s.1, 0) + s.2.1 +
            (s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1) + s.2.2.2.1.sum ∈ A :=
        A.add_mem (A.add_mem (A.add_mem (hexpMem s.1) hψA) hφeA)
          (bulkListSum_mem_of_mem A s.2.2.2.1 fun y hy => (hΛA y hy).1)
      rwa [hsum_e] at hmemsum
    exact ⟨hguard, hψA, hφeA, hΛA, hΨ, hreprφ, hΛrepr, hmem⟩
  · exfalso
    rw [if_neg hguard] at hterm
    exact hterm rfl

/-- The support of the star product summand family is finite. -/
theorem bulkStarTauV_support_finite
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hτ00 : τ 0 0 = 0)
    (a : J) (l : L) (m : J →₀ ℕ) :
    (Function.support (fun s : effectiveNumericalCurveClasses Y.structureMap ×
        (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) × List (L × (J →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N × ℕ =>
      if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
          (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
        (character s.1 * bulkStarCoeff theta a deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
          ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map fun p => (b.repr (τ p.1.1 p.1.2)) p.2).prod *
          (((fourierLeftBulkCoefficient theta a s.2.2.1.2 : ℤ) : ℂ) *
            (b.repr (τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1))) s.2.2.2.2.2.1)) •
          Polynomial.monomial s.2.2.2.2.2.2
            (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
              (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
              ((v s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1
              s.2.2.2.2.1)
      else 0)).Finite := by
  by_cases hmemAm : (l, m + Finsupp.single a 1) ∈ A
  · set F0 := (hAfinite (l, m + Finsupp.single a 1) hmemAm).toFinset with hF0
    set ElemFin : Finset (L × (J →₀ ℕ)) := insert 0 (F0.biUnion fun L0 => L0.toFinset) with hElemFin
    set SubSums : Finset (L × (J →₀ ℕ)) :=
      F0.biUnion fun L0 => L0.sublists.toFinset.image List.sum with hSubSums
    set ListsFin : Finset (List (L × (J →₀ ℕ))) :=
      F0.biUnion fun L0 => L0.sublists.toFinset with hListsFin
    set Bmax : ℕ := F0.sup List.length with hBmax
    set Vals : Finset L := ((ElemFin.image Prod.fst) ×ˢ (ElemFin.image Prod.fst) ×ˢ
      (SubSums.image Prod.fst)).image (fun t => l - (t.1 + t.2.1 + t.2.2)) with hVals
    set DdFin : Finset (effectiveNumericalCurveClasses Y.structureMap) :=
      Vals.biUnion fun V => (hexpFibFinite V).toFinset with hDdFin
    set KFin : Finset ℕ := ElemFin.biUnion fun ψ => (v ψ.1 ψ.2).support with hKFin
    have hfilter_sum : ∀ l0 : List (L × (J →₀ ℕ)),
        (l0.filter fun y => decide (y ≠ 0)).sum = l0.sum := by
      intro l0
      induction l0 with
      | nil => simp
      | cons x xs ih =>
        by_cases hx : x = 0
        · subst hx
          rw [List.filter_cons_of_neg (by simp), List.sum_cons, ih]
          simp
        · rw [List.filter_cons_of_pos (by simp [hx]), List.sum_cons, List.sum_cons, ih]
    have hP1fin : {P1 : Fin N →₀ ℕ | P1.sum (fun _ n => n) ≤ Bmax}.Finite := by
      refine Set.Finite.subset ((bulkLists_finite_of_length_le Bmax).image
        (fun l : List (Fin N) => ((l : Multiset (Fin N)).toFinsupp))) ?_
      intro P1 hP1
      refine ⟨P1.toMultiset.sort (· ≤ ·), ?_, ?_⟩
      · show (P1.toMultiset.sort (· ≤ ·)).length ≤ Bmax
        rw [Multiset.length_sort, Finsupp.card_toMultiset]
        exact hP1
      · show (((P1.toMultiset.sort (· ≤ ·)) : Multiset (Fin N)).toFinsupp) = P1
        rw [Multiset.sort_eq]
        exact Finsupp.toMultiset_toFinsupp P1
    have hfinprod : ((DdFin : Set (effectiveNumericalCurveClasses Y.structureMap)) ×ˢ (ElemFin : Set (L × (J →₀ ℕ))) ×ˢ
        ((ElemFin.image (fun y => (y.1, y.2 - Finsupp.single a 1)) : Finset (L × (J →₀ ℕ))) : Set (L × (J →₀ ℕ))) ×ˢ
        (ListsFin : Set (List (L × (J →₀ ℕ)))) ×ˢ ({P1 : Fin N →₀ ℕ | P1.sum (fun _ n => n) ≤ Bmax} : Set _) ×ˢ
        (Set.univ : Set (Fin N)) ×ˢ (KFin : Set ℕ)).Finite := by
      refine Set.Finite.prod (Finset.finite_toSet _) ?_
      refine Set.Finite.prod (Finset.finite_toSet _) ?_
      refine Set.Finite.prod (Finset.finite_toSet _) ?_
      refine Set.Finite.prod (Finset.finite_toSet _) ?_
      refine Set.Finite.prod hP1fin ?_
      exact Set.Finite.prod (Set.toFinite _) (Finset.finite_toSet _)
    refine Set.Finite.subset hfinprod ?_
    intro s hs
    rw [Function.mem_support] at hs
    obtain ⟨hguard, hψA, hφeA, hΛA, hΨ, hreprφ, hΛrepr, -⟩ :=
      bulkStarTauV_term_factors Y theta exponent character b deg B cor hIn τ v A hexpMem
        hτsupp hvsupp hτ00 a l m s hs
    set L0 : List (L × (J →₀ ℕ)) :=
      ((exponent s.1, 0) :: s.2.1 :: (s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1) ::
        s.2.2.2.1).filter (fun y => decide (y ≠ 0)) with hL0
    have hL0sum : L0.sum = (l, m + Finsupp.single a 1) := by
      rw [hL0, hfilter_sum, List.sum_cons, List.sum_cons, List.sum_cons,
        ← add_assoc, ← add_assoc]
      apply Prod.ext
      · show (exponent s.1, 0).1 + s.2.1.1 + (s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1).1 +
            s.2.2.2.1.sum.1 = l
        exact congrArg Prod.fst hguard.1
      · ext j
        have hj : s.2.1.2 j + s.2.2.1.2 j + s.2.2.2.1.sum.2 j = m j := by
          have h := DFunLike.congr_fun (congrArg Prod.snd hguard.1) j
          simpa using h
        simp only [Prod.snd_add, Prod.snd_zero, Finsupp.add_apply, Finsupp.zero_apply,
          Finsupp.single_apply, zero_add]
        by_cases hja : a = j <;> simp [hja] <;> omega
    have hL0mem : L0 ∈ F0 := by
      rw [hF0, (hAfinite (l, m + Finsupp.single a 1) hmemAm).mem_toFinset]
      refine ⟨?_, hL0sum⟩
      intro y hy
      rw [hL0, List.mem_filter] at hy
      refine ⟨?_, of_decide_eq_true hy.2⟩
      simp only [List.mem_cons] at hy
      rcases hy.1 with rfl | rfl | rfl | hyΛ
      · exact hexpMem s.1
      · exact hψA
      · exact hφeA
      · exact (hΛA y hyΛ).1
    have hψElem : s.2.1 ∈ ElemFin := by
      by_cases hψ0 : s.2.1 = 0
      · rw [hψ0]
        exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨L0, hL0mem, ?_⟩)
        rw [List.mem_toFinset, hL0, List.mem_filter]
        exact ⟨by simp, by simp [hψ0]⟩
    have hφeElem : (s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1) ∈ ElemFin := by
      have hne : (s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1) ≠ 0 := by
        intro h0
        have h := DFunLike.congr_fun (congrArg Prod.snd h0) a
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, Prod.snd_zero,
          Finsupp.zero_apply] at h
        omega
      refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨L0, hL0mem, ?_⟩)
      rw [List.mem_toFinset, hL0, List.mem_filter]
      exact ⟨by simp, by simp [hne]⟩
    have hφElem : s.2.2.1 ∈ ElemFin.image (fun y => (y.1, y.2 - Finsupp.single a 1)) := by
      refine Finset.mem_image.mpr ⟨(s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1), hφeElem, ?_⟩
      have hsub : (s.2.2.1.2 + Finsupp.single a 1) - Finsupp.single a 1 = s.2.2.1.2 := by
        ext j
        by_cases hj : a = j <;>
          simp [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.single_apply, hj]
      exact Prod.ext rfl hsub
    have hΛ1sub : List.Sublist s.2.2.2.1 L0 := by
      have hfilterΛ : s.2.2.2.1.filter (fun y => decide (y ≠ 0)) = s.2.2.2.1 := by
        rw [List.filter_eq_self]
        intro y hy
        simp [(hΛA y hy).2]
      have hL0eq : L0 = ((exponent s.1, 0) :: s.2.1 ::
          (s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1) :: s.2.2.2.1).filter
            (fun y => decide (y ≠ 0)) := rfl
      rw [hL0eq]
      have h1 : List.Sublist s.2.2.2.1 ((exponent s.1, 0) :: s.2.1 ::
          (s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1) :: s.2.2.2.1) :=
        List.sublist_append_right [(exponent s.1, 0), s.2.1,
          (s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1)] _
      have h2 := h1.filter (fun y => decide (y ≠ 0))
      rw [hfilterΛ] at h2
      exact h2
    have hΛElem : s.2.2.2.1 ∈ ListsFin :=
      Finset.mem_biUnion.mpr ⟨L0, hL0mem, List.mem_toFinset.mpr (List.mem_sublists.mpr hΛ1sub)⟩
    have hΛsumSub : s.2.2.2.1.sum ∈ SubSums :=
      Finset.mem_biUnion.mpr ⟨L0, hL0mem, Finset.mem_image.mpr
        ⟨s.2.2.2.1, List.mem_toFinset.mpr (List.mem_sublists.mpr hΛ1sub), rfl⟩⟩
    have hddElem : s.1 ∈ DdFin := by
      have hV : exponent s.1 ∈ Vals := by
        refine Finset.mem_image.mpr ⟨(s.2.1.1, s.2.2.1.1, s.2.2.2.1.sum.1), ?_, ?_⟩
        · refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
          · exact Finset.mem_image.mpr ⟨s.2.1, hψElem, rfl⟩
          · exact Finset.mem_image.mpr ⟨(s.2.2.1.1, s.2.2.1.2 + Finsupp.single a 1), hφeElem, rfl⟩
          · exact Finset.mem_image.mpr ⟨s.2.2.2.1.sum, hΛsumSub, rfl⟩
        · have h := congrArg Prod.fst hguard.1
          show l - (s.2.1.1 + s.2.2.1.1 + s.2.2.2.1.sum.1) = exponent s.1
          rw [sub_eq_iff_eq_add]
          calc l = exponent s.1 + s.2.1.1 + s.2.2.1.1 + s.2.2.2.1.sum.1 := h.symm
            _ = exponent s.1 + (s.2.1.1 + s.2.2.1.1 + s.2.2.2.1.sum.1) := by simp [add_assoc]
      exact Finset.mem_biUnion.mpr ⟨exponent s.1, hV, (hexpFibFinite _).mem_toFinset.mpr rfl⟩
    have hP1Elem : s.2.2.2.2.1 ∈ {P1 : Fin N →₀ ℕ | P1.sum (fun _ n => n) ≤ Bmax} := by
      show s.2.2.2.2.1.sum (fun _ n => n) ≤ Bmax
      calc s.2.2.2.2.1.sum (fun _ n => n) = (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length := by
            rw [Multiset.length_sort, Finsupp.card_toMultiset]
            rfl
        _ = s.2.2.2.1.length := hguard.2
        _ ≤ L0.length := hΛ1sub.length_le
        _ ≤ Bmax := Finset.le_sup hL0mem
    have hkElem : s.2.2.2.2.2.2 ∈ KFin :=
      Finset.mem_biUnion.mpr ⟨s.2.1, hψElem, Polynomial.mem_support_iff.mpr hΨ⟩
    exact Set.mem_prod.mpr ⟨Finset.mem_coe.mpr hddElem, Set.mem_prod.mpr
      ⟨Finset.mem_coe.mpr hψElem, Set.mem_prod.mpr
        ⟨Finset.mem_coe.mpr hφElem, Set.mem_prod.mpr
          ⟨Finset.mem_coe.mpr hΛElem, Set.mem_prod.mpr
            ⟨hP1Elem, Set.mem_prod.mpr ⟨Set.mem_univ _, Finset.mem_coe.mpr hkElem⟩⟩⟩⟩⟩⟩
  · refine Set.Finite.subset Set.finite_empty ?_
    intro s hs
    rw [Function.mem_support] at hs
    obtain ⟨-, -, -, -, -, -, -, hmem⟩ :=
      bulkStarTauV_term_factors Y theta exponent character b deg B cor hIn τ v A hexpMem
        hτsupp hvsupp hτ00 a l m s hs
    exact absurd hmem hmemAm

/-- A nonzero loop coefficient of the star product forces `(l, m + e_a) ∈ A`. -/
theorem bulkStarTauV_coeff_ne_zero_mem
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0)
    (hτ00 : τ 0 0 = 0)
    (a : J) (l : L) (m : J →₀ ℕ) (k : ℕ)
    (hk : ((bulkStarTauV Y theta exponent character b deg B cor τ v a l m).coeff k) ≠ 0) :
    (l, m + Finsupp.single a 1) ∈ A := by
  have hsupp := bulkStarTauV_support_finite Y theta exponent character b deg B cor hIn τ v A
    hAfinite hexpMem hexpFibFinite hτsupp hvsupp hτ00 a l m
  rw [bulkStarTauV_def] at hk
  by_contra hnotmem
  apply hk
  rw [finsum_eq_sum_of_support_subset _
    (fun s hs => Finset.mem_coe.mpr (hsupp.mem_toFinset.mpr hs)),
    Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun s hs => ?_
  by_cases hterm0 : (if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
        (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
      (character s.1 * bulkStarCoeff theta a deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
        ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map fun p => (b.repr (τ p.1.1 p.1.2)) p.2).prod *
        (((fourierLeftBulkCoefficient theta a s.2.2.1.2 : ℤ) : ℂ) *
          (b.repr (τ s.2.2.1.1 (s.2.2.1.2 + Finsupp.single a 1))) s.2.2.2.2.2.1)) •
        Polynomial.monomial s.2.2.2.2.2.2
          (bulkProdOrd Y b (fun t => decide (deg t % 2 = 1)) B cor
            (b s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
            ((v s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1
            s.2.2.2.2.1)
    else 0) = 0
  · rw [hterm0]
    simp
  · exfalso
    obtain ⟨-, -, -, -, -, -, -, hmem⟩ :=
      bulkStarTauV_term_factors Y theta exponent character b deg B cor hIn τ v A hexpMem
        hτsupp hvsupp hτ00 a l m s hterm0
    exact hnotmem hmem

/-- The support of a raw term family whose coefficient blocks shifted by
a fixed monomial lie in `A` is finite. -/
theorem bulkRawTerm_support_finite
    (Y : SmoothProjectiveComplexVariety)
    {L J : Type} [AddCommGroup L] [LinearOrder J]
    (theta : J → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (u : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (A : AddSubmonoid (L × (J →₀ ℕ)))
    (hAfinite : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) | (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hexpMem : ∀ d, (exponent d, 0) ∈ A)
    (hexpFibFinite : ∀ x : L, {d | exponent d = x}.Finite)
    (hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0)
    (hτ00 : τ 0 0 = 0)
    (c₀ : J →₀ ℕ)
    (hAw : ∀ l m k, ((u l m).coeff k) ≠ 0 → (l, m + c₀) ∈ A)
    (l : L) (m : J →₀ ℕ) (z : ℤ) :
    (Function.support
      (ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ u l m z)).Finite := by
  by_cases hrep : ∃ j, Odd (theta j) ∧ 1 < m j
  · refine Set.Finite.subset Set.finite_empty ?_
    intro t ht
    rw [Function.mem_support] at ht
    exfalso
    apply ht
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    exact if_pos (Or.inr (Or.inr (Or.inr (Or.inr hrep))))
  · have hkey : ∀ t : effectiveNumericalCurveClasses Y.structureMap × ℕ × Fin N ×
        (L × (J →₀ ℕ)) × List (Fin N × (L × (J →₀ ℕ))),
        ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ u l m z t ≠ 0 →
        (t.2.2.2.1.1, t.2.2.2.1.2 + c₀) ∈ A ∧
        (∀ y ∈ t.2.2.2.2.map Prod.snd, y ∈ A ∧ y ≠ 0) ∧
        ((u t.2.2.2.1.1 t.2.2.2.1.2).coeff t.2.1) ≠ 0 ∧
        exponent t.1 + ((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).map Prod.fst).sum = l ∧
        ((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).map Prod.snd).sum = m ∧
        (exponent t.1, 0) + (t.2.2.2.1.1, t.2.2.2.1.2 + c₀) +
          (t.2.2.2.2.map Prod.snd).sum = (l, m + c₀) := by
      intro t htne
      have hguard0 : ¬ (exponent t.1 +
            ((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).map Prod.fst).sum ≠ l ∨
          ((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).map Prod.snd).sum ≠ m ∨ (t.2.1 : ℤ) < z ∨
          ¬ (t.2.2.2.2.map Prod.fst).Pairwise (· ≤ ·) ∨
          (∃ j, Odd (theta j) ∧ 1 < m j)) := by
        intro hg
        apply htne
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        exact if_pos hg
      have hguard := hguard0
      push_neg at hguard
      obtain ⟨hsuml, hsumm, -, -, -⟩ := hguard
      have hcoeff0 : (b.repr ((u t.2.2.2.1.1 t.2.2.2.1.2).coeff t.2.1)) t.2.2.1 *
          (t.2.2.2.2.map fun x => (b.repr (τ x.2.1 x.2.2)) x.1).prod ≠ 0 := by
        intro hc0
        apply htne
        rw [ordinaryFourierSolutionRawTerm_def]
        dsimp only
        rw [if_neg hguard0]
        simp [hc0]
      obtain ⟨hv0, hτprod0⟩ := mul_ne_zero_iff.mp hcoeff0
      have hcoeffu : ((u t.2.2.2.1.1 t.2.2.2.1.2).coeff t.2.1) ≠ 0 := by
        intro h0
        exact hv0 (by simp [h0])
      have hvidxA : (t.2.2.2.1.1, t.2.2.2.1.2 + c₀) ∈ A :=
        hAw _ _ _ hcoeffu
      have hposA : ∀ y ∈ t.2.2.2.2.map Prod.snd, y ∈ A ∧ y ≠ 0 := by
        intro y hy
        obtain ⟨factor, hfactor, rfl⟩ := List.mem_map.mp hy
        have hterm0 : (b.repr (τ factor.2.1 factor.2.2)) factor.1 ≠ 0 := by
          intro h0eq
          apply hτprod0
          exact List.prod_eq_zero (h0eq ▸ List.mem_map.mpr ⟨factor, hfactor, rfl⟩)
        constructor
        · by_contra hnot
          exact hterm0 (by simp [hτsupp factor.2.1 factor.2.2 hnot])
        · intro hy0
          apply hterm0
          rw [hy0]
          show (b.repr (τ 0 0)) _ = 0
          rw [hτ00]
          simp
      have hsum_e : (exponent t.1, 0) + (t.2.2.2.1.1, t.2.2.2.1.2 + c₀) +
            (t.2.2.2.2.map Prod.snd).sum = (l, m + c₀) := by
        apply Prod.ext
        · show (exponent t.1, 0).1 + (t.2.2.2.1.1, t.2.2.2.1.2 + c₀).1 +
              (t.2.2.2.2.map Prod.snd).sum.1 = l
          have hpos1 : (t.2.2.2.2.map Prod.snd).sum.1 =
              ((t.2.2.2.2.map Prod.snd).map Prod.fst).sum :=
            congrArg Prod.fst (bulkListSum_pair _)
          rw [hpos1, add_assoc]
          exact hsuml
        · ext j
          have hj : t.2.2.2.1.2 j + (t.2.2.2.2.map Prod.snd).sum.2 j = m j := by
            have h2 : ((t.2.2.2.2.map Prod.snd).map Prod.snd).sum =
                (t.2.2.2.2.map Prod.snd).sum.2 := bulkListSum_snd _
            have h := DFunLike.congr_fun hsumm j
            simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, h2] at h
            exact h
          simp only [Prod.snd_add, Prod.snd_zero, Finsupp.add_apply, Finsupp.zero_apply,
            zero_add]
          omega
      exact ⟨hvidxA, hposA, hcoeffu, hsuml, hsumm, hsum_e⟩
    by_cases hmemAm : (l, m + c₀) ∈ A
    · set F0 := (hAfinite (l, m + c₀) hmemAm).toFinset with hF0
      set ElemFin : Finset (L × (J →₀ ℕ)) :=
        insert 0 (F0.biUnion fun L0 => L0.toFinset) with hElemFin
      set SubSums : Finset (L × (J →₀ ℕ)) :=
        F0.biUnion fun L0 => L0.sublists.toFinset.image List.sum with hSubSums
      set ListsFin : Finset (List (L × (J →₀ ℕ))) :=
        F0.biUnion fun L0 => L0.sublists.toFinset with hListsFin
      set Bmax : ℕ := F0.sup List.length with hBmax
      set Vals : Finset L := ((ElemFin.image Prod.fst) ×ˢ
        (SubSums.image Prod.fst)).image (fun t => l - (t.1 + t.2)) with hVals
      set DdFin : Finset (effectiveNumericalCurveClasses Y.structureMap) :=
        Vals.biUnion fun V => (hexpFibFinite V).toFinset with hDdFin
      set ElemFinV : Finset (L × (J →₀ ℕ)) :=
        ElemFin.image (fun y => (y.1, y.2 - c₀)) with hElemFinV
      set KFin : Finset ℕ := ElemFinV.biUnion fun y => (u y.1 y.2).support with hKFin
      have hfilter_sum : ∀ l0 : List (L × (J →₀ ℕ)),
          (l0.filter fun y => decide (y ≠ 0)).sum = l0.sum := by
        intro l0
        induction l0 with
        | nil => simp
        | cons x xs ih =>
          by_cases hx : x = 0
          · subst hx
            rw [List.filter_cons_of_neg (by simp), List.sum_cons, ih]
            simp
          · rw [List.filter_cons_of_pos (by simp [hx]), List.sum_cons, List.sum_cons, ih]
      have hfinprod : ((DdFin : Set (effectiveNumericalCurveClasses Y.structureMap)) ×ˢ (KFin : Set ℕ) ×ˢ (Set.univ : Set (Fin N)) ×ˢ
          (ElemFinV : Set (L × (J →₀ ℕ))) ×ˢ (ListsFin : Set (List (L × (J →₀ ℕ)))) ×ˢ
          ({w : List (Fin N) | w.length ≤ Bmax} : Set (List (Fin N)))).Finite := by
        refine Set.Finite.prod (Finset.finite_toSet _) ?_
        refine Set.Finite.prod (Finset.finite_toSet _) ?_
        refine Set.Finite.prod (Set.toFinite _) ?_
        refine Set.Finite.prod (Finset.finite_toSet _) ?_
        refine Set.Finite.prod (Finset.finite_toSet _) ?_
        exact bulkLists_finite_of_length_le Bmax
      have himage : ((fun t => (t.1, t.2.1, t.2.2.1, t.2.2.2.1,
            t.2.2.2.2.map Prod.snd, t.2.2.2.2.map Prod.fst)) ''
          Function.support
            (ordinaryFourierSolutionRawTerm theta exponent character b deg B cor τ u l m z)).Finite := by
        refine Set.Finite.subset hfinprod ?_
        rintro y ⟨t, ht, rfl⟩
        rw [Function.mem_support] at ht
        obtain ⟨hvidxA, hposA, hcoeffu, hsuml, hsumm, hsum_e⟩ := hkey t ht
        set L0 : List (L × (J →₀ ℕ)) :=
          ((exponent t.1, 0) :: (t.2.2.2.1.1, t.2.2.2.1.2 + c₀) ::
            t.2.2.2.2.map Prod.snd).filter (fun y => decide (y ≠ 0)) with hL0
        have hL0sum : L0.sum = (l, m + c₀) := by
          rw [hL0, hfilter_sum, List.sum_cons, List.sum_cons, ← add_assoc]
          exact hsum_e
        have hL0mem : L0 ∈ F0 := by
          rw [hF0, (hAfinite (l, m + c₀) hmemAm).mem_toFinset]
          refine ⟨?_, hL0sum⟩
          intro y hy
          rw [hL0, List.mem_filter] at hy
          refine ⟨?_, of_decide_eq_true hy.2⟩
          simp only [List.mem_cons] at hy
          rcases hy.1 with rfl | rfl | hypos
          · exact hexpMem t.1
          · exact hvidxA
          · exact (hposA y hypos).1
        have hveElem : (t.2.2.2.1.1, t.2.2.2.1.2 + c₀) ∈ ElemFin := by
          by_cases hne : (t.2.2.2.1.1, t.2.2.2.1.2 + c₀) = 0
          · rw [hne]
            exact Finset.mem_insert_self _ _
          refine Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨L0, hL0mem, ?_⟩)
          rw [List.mem_toFinset, hL0, List.mem_filter]
          exact ⟨by simp, by simp [hne]⟩
        have hvElem : t.2.2.2.1 ∈ ElemFinV := by
          refine Finset.mem_image.mpr
            ⟨(t.2.2.2.1.1, t.2.2.2.1.2 + c₀), hveElem, ?_⟩
          have hsub : (t.2.2.2.1.2 + c₀) - c₀ =
              t.2.2.2.1.2 := add_tsub_cancel_right _ _
          exact Prod.ext rfl hsub
        have hpossub : List.Sublist (t.2.2.2.2.map Prod.snd) L0 := by
          have hfilterpos : (t.2.2.2.2.map Prod.snd).filter (fun y => decide (y ≠ 0)) =
              t.2.2.2.2.map Prod.snd := by
            rw [List.filter_eq_self]
            intro y hy
            simp [(hposA y hy).2]
          have hL0eq : L0 = ((exponent t.1, 0) ::
              (t.2.2.2.1.1, t.2.2.2.1.2 + c₀) ::
              t.2.2.2.2.map Prod.snd).filter (fun y => decide (y ≠ 0)) := rfl
          rw [hL0eq]
          have h1 : List.Sublist (t.2.2.2.2.map Prod.snd) ((exponent t.1, 0) ::
              (t.2.2.2.1.1, t.2.2.2.1.2 + c₀) ::
              t.2.2.2.2.map Prod.snd) :=
            List.sublist_append_right [(exponent t.1, 0),
              (t.2.2.2.1.1, t.2.2.2.1.2 + c₀)] _
          have h2 := h1.filter (fun y => decide (y ≠ 0))
          rw [hfilterpos] at h2
          exact h2
        have hposElem : t.2.2.2.2.map Prod.snd ∈ ListsFin :=
          Finset.mem_biUnion.mpr ⟨L0, hL0mem,
            List.mem_toFinset.mpr (List.mem_sublists.mpr hpossub)⟩
        have hpossumSub : (t.2.2.2.2.map Prod.snd).sum ∈ SubSums :=
          Finset.mem_biUnion.mpr ⟨L0, hL0mem, Finset.mem_image.mpr
            ⟨t.2.2.2.2.map Prod.snd, List.mem_toFinset.mpr (List.mem_sublists.mpr hpossub), rfl⟩⟩
        have hddElem : t.1 ∈ DdFin := by
          have hV : exponent t.1 ∈ Vals := by
            refine Finset.mem_image.mpr ⟨(t.2.2.2.1.1, (t.2.2.2.2.map Prod.snd).sum.1), ?_, ?_⟩
            · refine Finset.mem_product.mpr ⟨?_, ?_⟩
              · exact Finset.mem_image.mpr
                  ⟨(t.2.2.2.1.1, t.2.2.2.1.2 + c₀), hveElem, rfl⟩
              · exact Finset.mem_image.mpr ⟨(t.2.2.2.2.map Prod.snd).sum, hpossumSub, rfl⟩
            · show l - (t.2.2.2.1.1 + (t.2.2.2.2.map Prod.snd).sum.1) = exponent t.1
              rw [sub_eq_iff_eq_add]
              calc l = exponent t.1 +
                    ((t.2.2.2.1 :: t.2.2.2.2.map Prod.snd).map Prod.fst).sum := hsuml.symm
                _ = exponent t.1 + (t.2.2.2.1.1 + (t.2.2.2.2.map Prod.snd).sum.1) := by
                    have hpos1 : (t.2.2.2.2.map Prod.snd).sum.1 =
                        ((t.2.2.2.2.map Prod.snd).map Prod.fst).sum :=
                      congrArg Prod.fst (bulkListSum_pair _)
                    rw [hpos1]
                    rfl
          exact Finset.mem_biUnion.mpr ⟨exponent t.1, hV, (hexpFibFinite _).mem_toFinset.mpr rfl⟩
        have hkElem : t.2.1 ∈ KFin :=
          Finset.mem_biUnion.mpr ⟨t.2.2.2.1, hvElem, Polynomial.mem_support_iff.mpr hcoeffu⟩
        have hlabElem : t.2.2.2.2.map Prod.fst ∈ {w : List (Fin N) | w.length ≤ Bmax} := by
          show (t.2.2.2.2.map Prod.fst).length ≤ Bmax
          calc (t.2.2.2.2.map Prod.fst).length = (t.2.2.2.2.map Prod.snd).length := by
                simp [List.length_map]
            _ ≤ L0.length := hpossub.length_le
            _ ≤ Bmax := Finset.le_sup hL0mem
        exact Set.mem_prod.mpr ⟨Finset.mem_coe.mpr hddElem, Set.mem_prod.mpr
          ⟨Finset.mem_coe.mpr hkElem, Set.mem_prod.mpr
            ⟨Set.mem_univ _, Set.mem_prod.mpr
              ⟨Finset.mem_coe.mpr hvElem, Set.mem_prod.mpr
                ⟨Finset.mem_coe.mpr hposElem, hlabElem⟩⟩⟩⟩⟩
      refine Set.Finite.of_finite_image himage ?_
      intro t1 _ t2 _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3, h4, hpos, hlab⟩ := h
      have hfactors : t1.2.2.2.2 = t2.2.2.2.2 := by
        rw [← bulkZipMapFstSnd t1.2.2.2.2, ← bulkZipMapFstSnd t2.2.2.2.2, hpos, hlab]
      exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 hfactors)))
    · refine Set.Finite.subset Set.finite_empty ?_
      intro t ht
      rw [Function.mem_support] at ht
      obtain ⟨hvidxA, hposA, -, -, -, hsum_e⟩ := hkey t ht
      have hmemsum := A.add_mem (A.add_mem (hexpMem t.1) hvidxA)
        (bulkListSum_mem_of_mem A _ fun y hy => (hposA y hy).1)
      rw [hsum_e] at hmemsum
      exact absurd hmemsum hmemAm

end HodgeAtoms
