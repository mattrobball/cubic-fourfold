module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.cross_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.koszul_reorder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset

public noncomputable section

open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

/-- The ordered product of powers of parity-compatible linear forms multiplies up to the
bulk Koszul sign of the concatenated sorted exponent words. -/
theorem sliceLinearWord_mul {K J : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    (p : K → ZMod 2) (theta : J → ℤ)
    (c : K → J →₀ ℂ) (hc : ∀ i j, c i j ≠ 0 → (Odd (theta j) ↔ p i = 1))
    (m₁ m₂ : J →₀ ℕ) :
    let L (j : J) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
      ∑ i, (c i j) • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i
    let W (m : J →₀ ℕ) := ((m.support.sort (· ≤ ·)).map fun j => L j ^ m j).prod
    W m₁ * W m₂ =
      bulkKoszulSign theta (m₁.toMultiset.sort (· ≤ ·) ++ m₂.toMultiset.sort (· ≤ ·)).get •
        W (m₁ + m₂) := by
  intro L W
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hcomm : ∀ x y : J, L x * L y =
      (if Odd (theta x) ∧ Odd (theta y) then (-1 : ℤ) else 1) • (L y * L x) := by
    intro x y
    have hXX : ∀ i j : K, (c i x • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i) *
        (c j y • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) =
        (if Odd (theta x) ∧ Odd (theta y) then (-1 : ℤ) else 1) •
        ((c j y • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) *
         (c i x • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i)) := by
      intro i j
      by_cases hcx : c i x = 0
      · simp [hcx]
      · by_cases hcy : c j y = 0
        · simp [hcy]
        · have hpi : Odd (theta x) ↔ p i = 1 := hc i x hcx
          have hpj : Odd (theta y) ↔ p j = 1 := hc j y hcy
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
            mul_comm (c j y) (c i x)]
          rw [SuperMvPowerSeries.X_mul_X (par := p) (σ := AlgHom.id ℂ ℂ) i j]
          by_cases hodd : Odd (theta x) ∧ Odd (theta y)
          · have hi1 : p i = 1 := hpi.mp hodd.1
            have hj1 : p j = 1 := hpj.mp hodd.2
            rw [ite_eq_left hodd, hi1, hj1, mul_one, uzpow_one]
            simp [Units.neg_smul, smul_neg]
          · rw [ite_eq_right hodd, one_smul]
            have h0 : p i * p j = 0 := by
              rcases hz2 (p i) with h1 | h1 <;> rcases hz2 (p j) with h2 | h2
              · simp [h1]
              · simp [h1]
              · simp [h2]
              · exact absurd ⟨hpi.mpr h1, hpj.mpr h2⟩ hodd
            rw [h0, uzpow_zero, one_smul]
    dsimp only [L]
    rw [Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    simp_rw [Finset.mul_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hXX j i
  have htoM : ∀ m : J →₀ ℕ, W m = ((m.toMultiset.sort (· ≤ ·)).map L).prod := by
    intro m
    dsimp only [W]
    have hrepl : ∀ (l : List J),
        ((l.flatMap fun j => List.replicate (m j) j).map L).prod =
          (l.map fun j => L j ^ m j).prod := by
      intro l
      induction l with
      | nil => rfl
      | cons a t ih =>
        rw [List.flatMap_cons, List.map_append, List.prod_append, ih,
          List.map_replicate, List.prod_replicate, List.map_cons, List.prod_cons]
    have hperm : List.Perm
        ((m.support.sort (· ≤ ·)).flatMap fun j => List.replicate (m j) j)
        (m.toMultiset.sort (· ≤ ·)) := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      have h1 := Multiset.coe_bind (m.support.sort (· ≤ ·)) (fun j => List.replicate (m j) j)
      rw [← h1, Finset.sort_eq]
      simp_rw [Multiset.coe_replicate]
      refine Multiset.ext.mpr fun x => ?_
      rw [Multiset.count_bind, Finsupp.count_toMultiset]
      simp only [Multiset.count_replicate]
      change (∑ a ∈ m.support, if a = x then m a else 0) = m x
      by_cases hx : x ∈ m.support
      · rw [Finset.sum_ite_eq' m.support x m, ite_eq_left hx]
      · rw [Finset.sum_ite_eq' m.support x m, ite_eq_right hx]
        exact (Finsupp.notMem_support_iff.mp hx).symm
    have hsorted : ((m.support.sort (· ≤ ·)).flatMap fun j => List.replicate (m j) j).Pairwise (· ≤ ·) := by
      rw [List.pairwise_flatMap]
      refine ⟨fun a _ => List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
      exact (Finset.pairwise_sort m.support (· ≤ ·)).imp fun {a b} hab x hx y hy => by
        rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
        exact hab
    have heq : (m.support.sort (· ≤ ·)).flatMap (fun j => List.replicate (m j) j) =
        m.toMultiset.sort (· ≤ ·) :=
      List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) hsorted
        (Multiset.pairwise_sort m.toMultiset (· ≤ ·)) hperm
    rw [← heq, hrepl]
  have hlist : ∀ l : List J, (l.map L).prod =
      bulkKoszulSign theta l.get • ((l.insertionSort (· ≤ ·)).map L).prod := by
    intro l
    induction l with
    | nil => simp [bulkKoszulSign_empty]
    | cons x t ih =>
      rw [List.map_cons, List.prod_cons, ih, mul_smul_comm,
        koszul_mul_prod_orderedInsert theta L hcomm x
          (t.insertionSort (· ≤ ·)) (List.pairwise_insertionSort (· ≤ ·) t),
        smul_smul, List.insertionSort_cons]
      have hsign : bulkKoszulSign theta (x :: t).get =
          bulkKoszulSign theta t.get * (-1 : ℤ) ^
            (t.countP fun y => decide (Odd (theta x) ∧ Odd (theta y) ∧ y < x)) := by
        have hℓ := bulkKoszulSign_succ theta (m := t.length) (x :: t).get
        have hτ : (fun i : Fin t.length => (x :: t).get i.succ) = t.get := by
          funext i; exact List.get_cons_succ'
        have hof : List.ofFn (fun i : Fin t.length => (x :: t).get i.succ) = t := by
          rw [hτ]; exact List.ofFn_get t
        have h0 : (x :: t).get (0 : Fin (t.length + 1)) = x := List.get_cons_zero
        rw [hℓ, h0, hof, hτ, mul_comm]
      have hcount : (t.insertionSort (· ≤ ·)).countP
          (fun y => decide (Odd (theta x) ∧ Odd (theta y) ∧ y < x)) =
          t.countP fun y => decide (Odd (theta x) ∧ Odd (theta y) ∧ y < x) :=
        (List.perm_insertionSort (· ≤ ·) t).countP_eq _
      rw [hsign, hcount]
  rw [htoM m₁, htoM m₂, htoM (m₁ + m₂), ← List.prod_append, ← List.map_append, hlist]
  congr 3
  have hperm : List.Perm
      ((m₁.toMultiset.sort (· ≤ ·) ++ m₂.toMultiset.sort (· ≤ ·)).insertionSort (· ≤ ·))
      ((m₁ + m₂).toMultiset.sort (· ≤ ·)) := by
    refine (List.perm_insertionSort (· ≤ ·) _).trans ?_
    rw [← Multiset.coe_eq_coe, ← Multiset.coe_add, Multiset.sort_eq, Multiset.sort_eq,
      Multiset.sort_eq, Finsupp.toMultiset_add]
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm)
    (List.pairwise_insertionSort (· ≤ ·) _)
    (Multiset.pairwise_sort (m₁ + m₂).toMultiset (· ≤ ·)) hperm

/-- A nonzero coefficient of an ordered product of powers of parity-compatible linear forms
has the same odd exponent count as the ambient monomial. -/
theorem sliceLinearWord_coeff_parity {K J : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    (p : K → ZMod 2) (deg : K → ℤ) (theta : J → ℤ)
    (hp : ∀ i, Odd (deg i) ↔ p i = 1)
    (c : K → J →₀ ℂ) (hc : ∀ i j, c i j ≠ 0 → (Odd (theta j) ↔ p i = 1))
    (m : J →₀ ℕ) (n : K →₀ ℕ)
    (hne : (((m.support.sort (· ≤ ·)).map fun j =>
      (∑ i, (c i j) • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i) ^ m j).prod).coeff n ≠ 0) :
    bulkOddExp deg n = bulkOddExp theta m := by
  let L (j : J) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ∑ i, (c i j) • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i
  let wJ (j : J) : ℤ := if Odd (theta j) then 1 else 0
  let wK (i : K) : ℤ := if Odd (deg i) then 1 else 0
  have hx : ∀ j (u : K →₀ ℕ), (L j).coeff u ≠ 0 → u.sum (fun i e => (e : ℤ) * wK i) = wJ j := by
    intro j u hu
    dsimp only [L] at hu
    rw [superCoeff_sum] at hu
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    rw [SuperMvPowerSeries.coeff_smul] at hi
    have hci : c i j ≠ 0 := left_ne_zero_of_smul hi
    have hu_eq : u = Finsupp.single i 1 := by
      by_contra hne'
      exact right_ne_zero_of_smul hi (SuperMvPowerSeries.coeff_X_ne hne')
    rw [hu_eq, Finsupp.sum_single_index (by simp), Nat.cast_one, one_mul]
    dsimp only [wK, wJ]
    have hiff : Odd (deg i) ↔ Odd (theta j) := (hp i).trans (hc i j hci).symm
    by_cases h : Odd (deg i)
    · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt hiff.mpr h)]
  have hw := superLinearForms_prod_weight wJ wK L hx m (m.support.sort (· ≤ ·)) n hne
  have hL : (n.sum fun i e => (e : ℤ) * wK i) = (bulkOddExp deg n : ℤ) := by
    rw [bulkOddExp_def]
    simp only [Finsupp.sum]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [wK]
    by_cases h : Odd (deg i) <;> simp [h]
  have hR : ((m.support.sort (· ≤ ·)).map fun j => (m j : ℤ) * wJ j).sum =
      (bulkOddExp theta m : ℤ) := by
    rw [← List.sum_toFinset (fun j => (m j : ℤ) * wJ j) (Finset.sort_nodup _ _),
      Finset.sort_toFinset, bulkOddExp_def]
    simp only [Finsupp.sum]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [wJ]
    by_cases h : Odd (theta j) <;> simp [h]
  rw [hL, hR] at hw
  exact_mod_cast hw

/-- The derivative sign twist commutes with finite-slice restriction whenever the slice
coordinates preserve parity. -/
theorem finiteSliceRestrictionCoefficient_bulkDerivSign
    {K J M : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    [AddCommGroup M] [Module ℂ M]
    (p : K → ZMod 2) (deg : K → ℤ) (theta : J → ℤ)
    (hp : ∀ i, Odd (deg i) ↔ p i = 1)
    (c : K → J →₀ ℂ) (hc : ∀ i j, c i j ≠ 0 → (Odd (theta j) ↔ p i = 1))
    (f : (J →₀ ℕ) → M) (a : K) (α : J) (hα : Odd (theta α) ↔ Odd (deg a)) (n : K →₀ ℕ) :
    finiteSliceRestrictionCoefficient p c
      (fun m => ((bulkDerivSign theta α m : ℤ) : ℂ) • f m) n =
      ((bulkDerivSign deg a n : ℤ) : ℂ) • finiteSliceRestrictionCoefficient p c f n := by
  rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  by_cases hne : (((m.support.sort (· ≤ ·)).map fun j =>
      (∑ i, (c i j) • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i) ^ m j).prod).coeff n = 0
  · rw [hne, zero_smul, zero_smul, smul_zero]
  · have hpar := sliceLinearWord_coeff_parity p deg theta hp c hc m n hne
    have hds : ((bulkDerivSign theta α m : ℤ) : ℂ) = ((bulkDerivSign deg a n : ℤ) : ℂ) := by
      rw [bulkDerivSign_eq_neg_one_pow, bulkDerivSign_eq_neg_one_pow, hpar]
      by_cases h1 : Odd (deg a)
      · rw [ite_eq_left (hα.mpr h1), ite_eq_left h1]
      · rw [ite_eq_right (fun h => h1 (hα.mp h)), ite_eq_right h1]
    rw [hds, smul_comm]

/-- Left bulk differentiation on a finite slice equals the coordinate-weighted sum of left
bulk derivatives on the ambient variables, restricted to the slice. -/
theorem finiteSliceRestrictionCoefficient_leftDeriv
    {K J M : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    [AddCommGroup M] [Module ℂ M]
    (p : K → ZMod 2) (deg : K → ℤ) (theta : J → ℤ)
    (hp : ∀ i, Odd (deg i) ↔ p i = 1)
    (c : K → J →₀ ℂ) (hc : ∀ i j, c i j ≠ 0 → (Odd (theta j) ↔ p i = 1))
    (f : (J →₀ ℕ) → M) (a : K) (n : K →₀ ℕ) :
    ((fourierLeftBulkCoefficient deg a n : ℤ) : ℂ) •
      finiteSliceRestrictionCoefficient p c f (n + Finsupp.single a 1) =
      ∑ α ∈ (c a).support, c a α •
        finiteSliceRestrictionCoefficient p c
          (fun m => ((fourierLeftBulkCoefficient theta α m : ℤ) : ℂ) • f (m + Finsupp.single α 1)) n := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hsq_iff : ∀ u : K →₀ ℕ, OddSquarefree p u ↔ ∀ i, Odd (deg i) → u i ≤ 1 := fun u => by
    rw [TauCeti.oddSquarefree_iff]
    exact forall_congr' fun i => ⟨fun h hi => h ((hp i).mp hi), fun h hi => h ((hp i).mpr hi)⟩
  let L (j : J) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ∑ i, (c i j) • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i
  let W (m : J →₀ ℕ) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ((m.support.sort (· ≤ ·)).map fun j => L j ^ m j).prod
  have hL_mul_self : ∀ x : J, Odd (theta x) → L x * L x = 0 := by
    intro x hx
    have hmul := sliceLinearWord_mul p theta c hc (Finsupp.single x 1) (Finsupp.single x 1)
    dsimp only at hmul
    -- Direct anti-commutation via `sliceLinearWord_mul` on `x`
    have hXX : ∀ i j : K, (c i x • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i) *
        (c j x • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) =
        -((c j x • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) j) *
         (c i x • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i)) := by
      intro i j
      by_cases hci : c i x = 0
      · simp [hci]
      · by_cases hcj : c j x = 0
        · simp [hcj]
        · have hi1 : p i = 1 := (hc i x hci).mp hx
          have hj1 : p j = 1 := (hc j x hcj).mp hx
          rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
            mul_comm (c j x) (c i x),
            SuperMvPowerSeries.X_mul_X (par := p) (σ := AlgHom.id ℂ ℂ) i j,
            hi1, hj1, mul_one, uzpow_one]
          simp [Units.neg_smul, smul_neg]
    have hneg : L x * L x = -(L x * L x) := by
      dsimp only [L]
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_neg_distrib]
      simp_rw [← Finset.sum_neg_distrib]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hXX i j
    have h2 : L x * L x + L x * L x = 0 := by
      nth_rewrite 1 [hneg]; exact neg_add_cancel _
    refine SuperMvPowerSeries.ext (funext fun u => ?_)
    have hc0 := congrArg (fun g : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) => g.coeff u) h2
    rw [SuperMvPowerSeries.coeff_add, SuperMvPowerSeries.coeff_zero, ← two_mul] at hc0
    exact (mul_eq_zero.mp hc0).resolve_left two_ne_zero
  have hW_zero_rep : ∀ m : J →₀ ℕ, (∃ j, Odd (theta j) ∧ 1 < m j) → W m = 0 := by
    rintro m ⟨j, hjodd, hlt⟩
    have hjmem : j ∈ m.support.sort (· ≤ ·) := by
      rw [Finset.mem_sort, Finsupp.mem_support_iff]; omega
    refine List.prod_eq_zero (List.mem_map.mpr ⟨j, hjmem, ?_⟩)
    obtain ⟨k, hk⟩ : ∃ k, m j = 2 + k := ⟨m j - 2, by omega⟩
    rw [hk, pow_add, pow_two, hL_mul_self j hjodd, zero_mul]
  have htw_tw : ∀ x : SuperMvPowerSeries p (AlgHom.id ℂ ℂ),
      SuperMvPowerSeries.twist p (AlgHom.id ℂ ℂ)
        (SuperMvPowerSeries.twist p (AlgHom.id ℂ ℂ) x) = x := by
    intro x
    refine SuperMvPowerSeries.ext (funext fun u => ?_)
    rw [SuperMvPowerSeries.coeff_twist, SuperMvPowerSeries.coeff_twist, AlgHom.id_apply,
      AlgHom.id_apply, smul_smul, ← mul_pow]
    simp
  have htw_L : ∀ j, SuperMvPowerSeries.twist p (AlgHom.id ℂ ℂ) (L j) =
      (if Odd (theta j) then (-1 : ℂ) else 1) • L j := by
    intro j
    dsimp only [L]
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_comm]
    by_cases hci : c i j = 0
    · simp [hci]
    · have hiff := hc i j hci
      by_cases hj : Odd (theta j)
      · rw [ite_eq_left hj, SuperMvPowerSeries.twist_X_of_odd (hiff.mp hj), neg_one_smul]
      · have hpi0 : p i = 0 := (hz2 (p i)).resolve_right (fun h => hj (hiff.mpr h))
        rw [ite_eq_right hj, SuperMvPowerSeries.twist_X_of_even hpi0, one_smul]
  let DL : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) →ₗ[ℂ] SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    if p a = 1 then
      (SuperMvPowerSeries.twist p (AlgHom.id ℂ ℂ)).toLinearMap.comp
        (SuperMvPowerSeries.pderiv p (AlgHom.id ℂ ℂ) a)
    else SuperMvPowerSeries.pderiv p (AlgHom.id ℂ ℂ) a
  have hDL_coeff : ∀ g u, (DL g).coeff u =
      ((fourierLeftBulkCoefficient deg a u : ℤ) : ℂ) * g.coeff (u + Finsupp.single a 1) := by
    intro g u
    dsimp only [DL]
    by_cases hsq : OddSquarefree p (u + Finsupp.single a 1)
    · have hno : ¬ ∃ i, Odd (deg i) ∧ 1 < u i + Finsupp.single a 1 i := by
        rintro ⟨i, hi, hlt⟩
        have hle := (hsq_iff _).mp hsq i hi
        rw [Finsupp.add_apply] at hle; omega
      rw [fourierLeftBulkCoefficient_def, ite_eq_right hno]
      have hcoeff : (SuperMvPowerSeries.pderiv p (AlgHom.id ℂ ℂ) a g).coeff u =
          ((u a : ℂ) + 1) * (((-1 : ℤˣ) ^ koszulExponent p u (Finsupp.single a 1)) •
            g.coeff (u + Finsupp.single a 1)) :=
        SuperMvPowerSeries.coeff_pderiv a g u
      by_cases ha : p a = 1
      · have ha_odd : Odd (deg a) := (hp a).mpr ha
        rw [ite_eq_left ha, ite_eq_left ha_odd]
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
        rw [SuperMvPowerSeries.coeff_twist, AlgHom.id_apply, hcoeff]
        have hua : u a = 0 := by
          have hle := (hsq_iff _).mp hsq a ha_odd
          rw [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
        have hswap : koszulExponent p u (Finsupp.single a 1) +
            koszulExponent p (Finsupp.single a 1) u = oddDegree p u := by
          rw [koszulExponent_apply, koszulExponent_apply, oddDegree_apply]
          have hs1 : (Finsupp.single a (1 : ℕ)).sum
              (fun γ m => u.sum fun η n => if η < γ ∧ p γ = 1 ∧ p η = 1 then n * m else 0) =
              u.sum fun η n => if η < a ∧ p a = 1 ∧ p η = 1 then n else 0 := by
            rw [Finsupp.sum_single_index (by simp)]
            apply Finsupp.sum_congr; intro η _; simp
          have hs2 : u.sum (fun γ m => (Finsupp.single a (1 : ℕ)).sum
              fun η n => if η < γ ∧ p γ = 1 ∧ p η = 1 then n * m else 0) =
              u.sum fun γ m => if a < γ ∧ p γ = 1 ∧ p a = 1 then m else 0 := by
            apply Finsupp.sum_congr; intro γ _
            rw [Finsupp.sum_single_index (by simp)]; simp
          rw [hs1, hs2, ← Finsupp.sum_add]
          apply Finsupp.sum_congr
          intro i hi
          have hne : i ≠ a := by intro heq; subst heq; exact Finsupp.mem_support_iff.mp hi hua
          by_cases hi1 : p i = 1
          · rcases lt_trichotomy a i with hlt | heq | hgt
            · simp [ha, hi1, hlt, not_lt.mpr (le_of_lt hlt)]
            · exact absurd heq.symm hne
            · simp [ha, hi1, hgt, not_lt.mpr (le_of_lt hgt)]
          · simp [ha, hi1]
        have hks : koszulExponent p (Finsupp.single a 1) u =
            u.sum fun i e => if i < a ∧ Odd (deg i) then e else 0 := by
          rw [koszulExponent_apply, Finsupp.sum_single_index (by simp)]
          apply Finsupp.sum_congr
          intro i _
          by_cases h1 : i < a ∧ Odd (deg i)
          · simp [h1, ha, (hp i).mp h1.2]
          · have h2 : ¬ (i < a ∧ p a = 1 ∧ p i = 1) := fun hh => h1 ⟨hh.1, (hp i).mpr hh.2.2⟩
            simp [h1, h2]
        have hpow : ((-1 : ℤˣ) ^ oddDegree p u) * ((-1 : ℤˣ) ^ koszulExponent p u (Finsupp.single a 1)) =
            (-1 : ℤˣ) ^ koszulExponent p (Finsupp.single a 1) u := by
          rw [← pow_add]
          have hsum : oddDegree p u + koszulExponent p u (Finsupp.single a 1) =
              koszulExponent p (Finsupp.single a 1) u + 2 * koszulExponent p u (Finsupp.single a 1) := by
            omega
          rw [hsum, pow_add, pow_mul]; simp
        rw [hua]
        simp only [Nat.cast_zero, zero_add, one_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, mul_one]
        rw [smul_smul, hpow, hks]
        rcases Nat.even_or_odd (u.sum fun i e => if i < a ∧ Odd (deg i) then e else 0) with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, ← two_mul, pow_mul, pow_mul]; simp
        · rw [hk, pow_succ, pow_succ, pow_mul, pow_mul]; simp [Units.neg_smul]
      · have ha_not : ¬ Odd (deg a) := fun h => ha ((hp a).mp h)
        rw [ite_eq_right ha, ite_eq_right ha_not, hcoeff]
        have hkz : koszulExponent p u (Finsupp.single a 1) = 0 := by
          rw [koszulExponent_apply]
          change ∑ i ∈ u.support, (Finsupp.single a (1 : ℕ)).sum
            (fun η n => if η < i ∧ p i = 1 ∧ p η = 1 then n * u i else 0) = 0
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [Finsupp.sum_single_index (by simp)]
          simp [ha]
        rw [hkz]; simp
    · have hrep : ∃ i, Odd (deg i) ∧ 1 < u i + Finsupp.single a 1 i := by
        by_contra h
        apply hsq
        rw [hsq_iff]
        intro i hi
        by_contra hgt
        push Not at hgt
        exact h ⟨i, hi, by simpa [Finsupp.add_apply] using hgt⟩
      rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd deg a u hrep, Int.cast_zero, zero_mul]
      have hg0 : g.coeff (u + Finsupp.single a 1) = 0 :=
        g.coeff_eq_zero_of_not_oddSquarefree hsq
      by_cases ha : p a = 1
      · rw [ite_eq_left ha]
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
        rw [SuperMvPowerSeries.coeff_twist, AlgHom.id_apply,
          SuperMvPowerSeries.coeff_pderiv, hg0, smul_zero, mul_zero, smul_zero]
      · rw [ite_eq_right ha, SuperMvPowerSeries.coeff_pderiv, hg0, smul_zero, mul_zero]
  have hDL_mul : ∀ x y, DL (x * y) = DL x * y +
      (if p a = 1 then SuperMvPowerSeries.twist p (AlgHom.id ℂ ℂ) x else x) * DL y := by
    intro x y
    dsimp only [DL]
    by_cases ha : p a = 1
    · rw [ite_eq_left ha, ite_eq_left ha]
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [SuperMvPowerSeries.pderiv_mul_of_odd ha, map_add, map_mul, map_mul, htw_tw, add_comm]
    · have ha0 : p a = 0 := (hz2 (p a)).resolve_right ha
      rw [ite_eq_right ha, ite_eq_right ha, SuperMvPowerSeries.pderiv_mul_of_even ha0, add_comm]
  have hDL_L : ∀ j, DL (L j) = SuperMvPowerSeries.C p (AlgHom.id ℂ ℂ) (c a j) := by
    intro j
    have hX : ∀ i, DL (SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i) =
        if i = a then 1 else 0 := by
      intro i
      dsimp only [DL]
      by_cases ha : p a = 1
      · rw [ite_eq_left ha]
        simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, SuperMvPowerSeries.pderiv_X]
        split_ifs <;> simp
      · rw [ite_eq_right ha, SuperMvPowerSeries.pderiv_X]
    dsimp only [L]
    rw [map_sum]
    have hterm : ∀ i, DL (c i j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i) =
        if i = a then c a j • (1 : SuperMvPowerSeries p (AlgHom.id ℂ ℂ)) else 0 := by
      intro i
      rw [map_smul, hX i]
      split_ifs with hi
      · subst hi; rfl
      · simp
    simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    refine SuperMvPowerSeries.ext (funext fun u => ?_)
    rw [SuperMvPowerSeries.coeff_smul, SuperMvPowerSeries.coeff_one, SuperMvPowerSeries.coeff_C]
    split_ifs <;> simp
  have hW_single : ∀ j : J, W (Finsupp.single j 1) = L j := by
    intro j
    dsimp only [W]
    have hsupp : (Finsupp.single j (1 : ℕ)).support = {j} := Finsupp.support_single j one_ne_zero
    rw [hsupp, Finset.sort_singleton]
    simp
  have hW_min : ∀ (j : J) (m' : J →₀ ℕ), (∀ k ∈ m'.support, j ≤ k) →
      W (Finsupp.single j 1 + m') = L j * W m' := by
    intro j m' hmin
    have hmul := sliceLinearWord_mul p theta c hc (Finsupp.single j 1) m'
    change W (Finsupp.single j 1) * W m' =
      bulkKoszulSign theta ((Finsupp.single j 1).toMultiset.sort (· ≤ ·) ++
        m'.toMultiset.sort (· ≤ ·)).get • W (Finsupp.single j 1 + m') at hmul
    rw [hW_single j] at hmul
    rw [hmul]
    have hks : bulkKoszulSign theta ((Finsupp.single j 1).toMultiset.sort (· ≤ ·) ++
        m'.toMultiset.sort (· ≤ ·)).get = 1 := by
      rw [bulkKoszulSign_sort_append, bulkCrossExp_def, Finsupp.sum_single_index (by simp)]
      have hz : (m'.sum fun k nk => if Odd (theta j) ∧ Odd (theta k) ∧ k < j then nk else 0) = 0 := by
        dsimp only [Finsupp.sum]
        refine Finset.sum_eq_zero fun k hk => ?_
        have hle := hmin k hk
        simp [not_lt.mpr hle]
      rw [hz, mul_zero, pow_zero]
    rw [hks, one_smul]
  have hDL_word : ∀ (d : ℕ) (m : J →₀ ℕ), Finsupp.degree m = d →
      DL (W m) =
        ∑ α ∈ (c a).support,
          (c a α * (if 1 ≤ m α then
            ((fourierLeftBulkCoefficient theta α (m - Finsupp.single α 1) : ℤ) : ℂ) else 0)) •
            W (m - Finsupp.single α 1) := by
    intro d
    induction d with
    | zero =>
      intro m hm
      have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).mp hm
      subst hm0
      have hW0 : W 0 = 1 := by simp [W]
      have hDL1 : DL 1 = 0 := by
        dsimp only [DL]
        split_ifs <;> simp [SuperMvPowerSeries.pderiv_one]
      rw [hW0, hDL1]
      exact (Finset.sum_eq_zero fun α _ => by simp).symm
    | succ d ih =>
      intro m hm
      have hne : m.support.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at h
        rw [h, map_zero] at hm; omega
      let j : J := m.support.min' hne
      have hj_mem : j ∈ m.support := Finset.min'_mem m.support hne
      have hj_pos : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj_mem)
      let m' : J →₀ ℕ := m - Finsupp.single j 1
      have hm_eq : m = Finsupp.single j 1 + m' := by
        ext k
        simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases h : j = k
        · subst h; rw [ite_eq_left rfl]; omega
        · simp [h]
      have hmin_m' : ∀ k ∈ m'.support, j ≤ k := by
        intro k hk
        have hk' : k ∈ m.support := by
          rw [Finsupp.mem_support_iff] at hk ⊢
          intro h0; apply hk; simp [m', h0]
        exact Finset.min'_le m.support k hk'
      have hdeg_m' : Finsupp.degree m' = d := by
        have h1 : Finsupp.degree m = Finsupp.degree (Finsupp.single j 1) + Finsupp.degree m' := by
          conv_lhs => rw [hm_eq]
          exact map_add Finsupp.degree _ _
        rw [Finsupp.degree_single] at h1; omega
      have hWm : W m = L j * W m' := by
        conv_lhs => rw [hm_eq]
        exact hW_min j m' hmin_m'
      rw [hWm, hDL_mul, hDL_L j, ih m' hdeg_m']
      have hCmul : SuperMvPowerSeries.C p (AlgHom.id ℂ ℂ) (c a j) * W m' = c a j • W m' := by
        refine SuperMvPowerSeries.ext (funext fun u => ?_)
        rw [SuperMvPowerSeries.coeff_C_mul, SuperMvPowerSeries.coeff_smul, smul_eq_mul]
      rw [hCmul]
      have htwL : (if p a = 1 then SuperMvPowerSeries.twist p (AlgHom.id ℂ ℂ) (L j) else L j) =
          (if p a = 1 ∧ Odd (theta j) then (-1 : ℂ) else 1) • L j := by
        by_cases ha : p a = 1
        · rw [ite_eq_left ha, htw_L j]
          by_cases hj : Odd (theta j)
          · rw [ite_eq_left hj, ite_eq_left ⟨ha, hj⟩]
          · rw [ite_eq_right hj, ite_eq_right (fun h => hj h.2)]
        · rw [ite_eq_right ha, ite_eq_right (fun h => ha h.1), one_smul]
      rw [htwL, smul_mul_assoc, Finset.mul_sum, Finset.smul_sum]
      have hfirst : c a j • W m' =
          ∑ α ∈ (c a).support, (if α = j then c a α else 0) • W m' := by
        simp_rw [ite_smul, zero_smul]
        by_cases hjc : j ∈ (c a).support
        · rw [Finset.sum_ite_eq' (c a).support j (fun α => c a α • W m'), ite_eq_left hjc]
        · have hcj0 : c a j = 0 := Finsupp.notMem_support_iff.mp hjc
          rw [hcj0, zero_smul]
          refine (Finset.sum_eq_zero fun α hα => ?_).symm
          have hne' : α ≠ j := fun h => hjc (h ▸ hα)
          rw [ite_eq_right hne']
      rw [hfirst, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α hα => ?_
      have hca : c a α ≠ 0 := Finsupp.mem_support_iff.mp hα
      have hα_odd : Odd (theta α) ↔ p a = 1 := hc a α hca
      rw [mul_smul_comm, smul_smul]
      by_cases hαj : α = j
      · subst hαj
        rw [ite_eq_left rfl, ite_eq_left hj_pos]
        by_cases hjodd : Odd (theta j)
        · have ha1 : p a = 1 := hα_odd.mp hjodd
          by_cases hm'j : 1 ≤ m' j
          · have hrep : ∃ i, Odd (theta i) ∧ 1 < m' i + Finsupp.single j 1 i :=
              ⟨j, hjodd, by simp; omega⟩
            rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd theta j m' hrep,
              Int.cast_zero, mul_zero, zero_smul, ite_eq_left hm'j, ite_eq_left ⟨ha1, hjodd⟩]
            by_cases hm'rep : ∃ i, Odd (theta i) ∧ 1 < m' i
            · have hW0 : W m' = 0 := hW_zero_rep m' hm'rep
              have hrep_sub : ∃ i, Odd (theta i) ∧
                  1 < (m' - Finsupp.single j (1 : ℕ)) i + Finsupp.single j (1 : ℕ) i := by
                obtain ⟨i, hiodd, hilt⟩ := hm'rep
                refine ⟨i, hiodd, ?_⟩
                simp only [Finsupp.tsub_apply, Finsupp.single_apply]
                by_cases h : j = i
                · subst h; rw [ite_eq_left rfl]; omega
                · simp [h]; omega
              rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd theta j _ hrep_sub,
                hW0, smul_zero, Int.cast_zero, mul_zero, mul_zero, zero_smul, add_zero]
            · have hm'1 : m' j = 1 := by
                by_contra hne1; exact hm'rep ⟨j, hjodd, by omega⟩
              have hmin_sub : ∀ k ∈ (m' - Finsupp.single j 1).support, j ≤ k := by
                intro k hk
                refine hmin_m' k ?_
                rw [Finsupp.mem_support_iff] at hk ⊢
                intro h0; apply hk; simp [h0]
              have hLm' : L j * W (m' - Finsupp.single j 1) = W m' := by
                rw [← hW_min j (m' - Finsupp.single j 1) hmin_sub]
                congr 1; ext k
                simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                by_cases h : j = k
                · subst h; rw [ite_eq_left rfl]; omega
                · simp [h]
              have hrep_sub : ¬ ∃ i, Odd (theta i) ∧
                  1 < (m' - Finsupp.single j (1 : ℕ)) i + Finsupp.single j (1 : ℕ) i := by
                rintro ⟨i, hiodd, hilt⟩
                apply hm'rep; refine ⟨i, hiodd, ?_⟩
                simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hilt
                by_cases h : j = i
                · subst h; rw [ite_eq_left rfl] at hilt; omega
                · simp [h] at hilt; omega
              have hfl1 : fourierLeftBulkCoefficient theta j (m' - Finsupp.single j 1) = 1 := by
                rw [fourierLeftBulkCoefficient_def, ite_eq_right hrep_sub, ite_eq_left hjodd]
                have hsum0 : ((m' - Finsupp.single j 1).sum
                    fun i e => if i < j ∧ Odd (theta i) then e else 0) = 0 := by
                  dsimp only [Finsupp.sum]
                  refine Finset.sum_eq_zero fun k hk => ?_
                  have hle := hmin_sub k hk
                  simp [not_lt.mpr hle]
                rw [hsum0, pow_zero, one_mul]; simp [hm'1]
              rw [hfl1, hLm', Int.cast_one, mul_one, neg_one_mul, neg_smul, add_neg_cancel]
          · rw [ite_eq_right hm'j, mul_zero, mul_zero, zero_smul, add_zero]
            by_cases hrep' : ∃ i, Odd (theta i) ∧ 1 < m' i + Finsupp.single j 1 i
            · obtain ⟨i, hiodd, hilt⟩ := hrep'
              have hi_ne : i ≠ j := by intro h; subst h; simp at hilt; omega
              have hW0 : W m' = 0 := hW_zero_rep m'
                ⟨i, hiodd, by simp [Ne.symm hi_ne] at hilt; omega⟩
              rw [hW0, smul_zero, smul_zero]
            · rw [fourierLeftBulkCoefficient_def, ite_eq_right hrep', ite_eq_left hjodd]
              have hsum0 : (m'.sum fun i e => if i < j ∧ Odd (theta i) then e else 0) = 0 := by
                dsimp only [Finsupp.sum]
                refine Finset.sum_eq_zero fun k hk => ?_
                have hle := hmin_m' k hk
                simp [not_lt.mpr hle]
              have hm'0 : m' j = 0 := by omega
              rw [hsum0, pow_zero, one_mul, hm'0]; simp; rfl
        · have ha0 : p a ≠ 1 := fun h => hjodd (hα_odd.mpr h)
          rw [ite_eq_right (fun h => ha0 h.1), one_mul]
          by_cases hrep' : ∃ i, Odd (theta i) ∧ 1 < m' i + Finsupp.single j 1 i
          · obtain ⟨i, hiodd, hilt⟩ := hrep'
            have hi_ne : i ≠ j := by intro h; subst h; exact hjodd hiodd
            have hm'i : 1 < m' i := by simp [Ne.symm hi_ne] at hilt; omega
            have hW0 : W m' = 0 := hW_zero_rep m' ⟨i, hiodd, hm'i⟩
            have hW0' : W (m' - Finsupp.single j 1) = 0 :=
              hW_zero_rep (m' - Finsupp.single j 1)
                ⟨i, hiodd, by simp [Finsupp.tsub_apply, Ne.symm hi_ne]; omega⟩
            rw [hW0, hW0', smul_zero, mul_zero, smul_zero, add_zero, smul_zero]
          · conv_rhs =>
              rw [show m - Finsupp.single j 1 = m' from rfl,
                fourierLeftBulkCoefficient_def, ite_eq_right hrep', ite_eq_right hjodd,
                pow_zero, one_mul]
            by_cases hm'j : 1 ≤ m' j
            · rw [ite_eq_left hm'j]
              have hrep'' : ¬ ∃ i, Odd (theta i) ∧
                  1 < (m' - Finsupp.single j (1 : ℕ)) i + Finsupp.single j (1 : ℕ) i := by
                rintro ⟨i, hiodd, hilt⟩
                apply hrep'; refine ⟨i, hiodd, ?_⟩
                have hi_ne : i ≠ j := by intro h; subst h; exact hjodd hiodd
                simp [Finsupp.tsub_apply, Ne.symm hi_ne] at hilt ⊢; omega
              rw [fourierLeftBulkCoefficient_def, ite_eq_right hrep'', ite_eq_right hjodd, pow_zero, one_mul]
              have hmin_sub : ∀ k ∈ (m' - Finsupp.single j 1).support, j ≤ k := by
                intro k hk
                refine hmin_m' k ?_
                rw [Finsupp.mem_support_iff] at hk ⊢
                intro h0; apply hk; simp [h0]
              have hLm' : L j * W (m' - Finsupp.single j 1) = W m' := by
                rw [← hW_min j (m' - Finsupp.single j 1) hmin_sub]
                congr 1; ext k
                simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
                by_cases h : j = k
                · subst h; rw [ite_eq_left rfl]; omega
                · simp [h]
              rw [hLm', ← add_smul]
              congr 1
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
              push_cast
              rw [Nat.cast_sub hm'j]
              simp; ring
            · rw [ite_eq_right hm'j, mul_zero, zero_smul, add_zero]
              have hm'0 : m' j = 0 := by omega
              rw [hm'0]; simp
      · rw [ite_eq_right hαj, zero_smul, zero_add]
        have hm_α : m α = m' α := by simp [m', Finsupp.tsub_apply, Ne.symm hαj]
        rw [hm_α]
        by_cases hm'α : 1 ≤ m' α
        · rw [ite_eq_left hm'α, ite_eq_left hm'α]
          have hsub_eq : m - Finsupp.single α 1 = Finsupp.single j 1 + (m' - Finsupp.single α 1) := by
            ext k
            simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
            by_cases hkj : j = k
            · subst hkj
              rw [ite_eq_left rfl, ite_eq_right hαj]; omega
            · by_cases hkα : α = k
              · subst hkα; simp [hkj]
              · simp [hkj, hkα]
          have hmin_sub : ∀ k ∈ (m' - Finsupp.single α 1).support, j ≤ k := by
            intro k hk
            refine hmin_m' k ?_
            rw [Finsupp.mem_support_iff] at hk ⊢
            intro h0; apply hk; simp [h0]
          have hLm' : L j * W (m' - Finsupp.single α 1) = W (m - Finsupp.single α 1) := by
            rw [hsub_eq, hW_min j (m' - Finsupp.single α 1) hmin_sub]
          rw [hLm']
          by_cases hrep_m : ∃ i, Odd (theta i) ∧ 1 < m i
          · have hrep1 : ∃ i, Odd (theta i) ∧
                1 < (m - Finsupp.single α (1 : ℕ)) i + Finsupp.single α (1 : ℕ) i := by
              obtain ⟨i, hiodd, hilt⟩ := hrep_m
              refine ⟨i, hiodd, ?_⟩
              simp only [Finsupp.tsub_apply, Finsupp.single_apply]
              by_cases h : α = i
              · subst h; rw [ite_eq_left rfl]; omega
              · simp [h]; omega
            rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd theta α _ hrep1,
              Int.cast_zero, mul_zero, zero_smul]
            by_cases hrep_sub : ∃ i, Odd (theta i) ∧ 1 < (m - Finsupp.single α (1 : ℕ)) i
            · rw [hW_zero_rep _ hrep_sub, smul_zero]
            · obtain ⟨i, hiodd, hilt⟩ := hrep_m
              have hiα : i = α := by
                by_contra hne'
                apply hrep_sub; refine ⟨i, hiodd, ?_⟩
                simp [Finsupp.tsub_apply, Ne.symm hne', hilt]
              have hrep2 : ∃ k, Odd (theta k) ∧
                  1 < (m' - Finsupp.single α (1 : ℕ)) k + Finsupp.single α (1 : ℕ) k := by
                refine ⟨α, hiα ▸ hiodd, ?_⟩
                simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
                rw [hiα] at hilt; omega
              rw [fourierLeftBulkCoefficient_eq_zero_of_repeated_odd theta α _ hrep2,
                Int.cast_zero, mul_zero, mul_zero, zero_smul]
          · have hrep1 : ¬ ∃ i, Odd (theta i) ∧
                1 < (m - Finsupp.single α (1 : ℕ)) i + Finsupp.single α (1 : ℕ) i := by
              rintro ⟨i, hiodd, hilt⟩
              apply hrep_m; refine ⟨i, hiodd, ?_⟩
              simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hilt
              by_cases h : α = i
              · subst h; rw [ite_eq_left rfl] at hilt; omega
              · simp [h] at hilt; omega
            have hrep2 : ¬ ∃ i, Odd (theta i) ∧
                1 < (m' - Finsupp.single α (1 : ℕ)) i + Finsupp.single α (1 : ℕ) i := by
              rintro ⟨i, hiodd, hilt⟩
              apply hrep_m; refine ⟨i, hiodd, ?_⟩
              simp only [Finsupp.tsub_apply, Finsupp.single_apply] at hilt
              have hm'le : m' i ≤ m i := by
                simp only [m', Finsupp.tsub_apply]; exact Nat.sub_le _ _
              by_cases h1 : α = i
              · subst h1; rw [ite_eq_left rfl] at hilt; omega
              · rw [ite_eq_right h1] at hilt; omega
            have hjltα : j < α := by
              have hα_mem : α ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
              exact lt_of_le_of_ne (Finset.min'_le m.support α hα_mem) (Ne.symm hαj)
            rw [fourierLeftBulkCoefficient_def, ite_eq_right hrep2,
              fourierLeftBulkCoefficient_def, ite_eq_right hrep1]
            have hcnt_eq : (m - Finsupp.single α (1 : ℕ)) α = (m' - Finsupp.single α (1 : ℕ)) α := by
              simp [Finsupp.tsub_apply, Finsupp.single_eq_same, hm_α]
            rw [hcnt_eq]
            congr 1
            by_cases hαo : Odd (theta α)
            · have ha1 : p a = 1 := hα_odd.mp hαo
              rw [ite_eq_left hαo, ite_eq_left hαo]
              have hsum_add : ((m - Finsupp.single α 1).sum
                  fun i e => if i < α ∧ Odd (theta i) then e else 0) =
                  (if Odd (theta j) then 1 else 0) +
                  ((m' - Finsupp.single α 1).sum
                    fun i e => if i < α ∧ Odd (theta i) then e else 0) := by
                rw [hsub_eq, Finsupp.sum_add_index' (by intro i; simp)
                  (by intro i e1 e2; by_cases hc' : i < α ∧ Odd (theta i) <;> simp [hc']),
                  Finsupp.sum_single_index (by simp)]
                simp [hjltα]
              rw [hsum_add]
              by_cases hjo : Odd (theta j)
              · simp [ha1, hjo, pow_add]
              · simp [ha1, hjo]
            · have ha0 : p a ≠ 1 := fun h => hαo (hα_odd.mpr h)
              rw [ite_eq_right hαo, ite_eq_right hαo, ite_eq_right (fun h => ha0 h.1), one_mul]
        · rw [ite_eq_right hm'α, ite_eq_right hm'α, mul_zero, mul_zero, zero_smul, zero_smul]
  rw [finiteSliceRestrictionCoefficient_def, Finset.smul_sum]
  let supp : Finset J := Finset.univ.biUnion fun i => (c i).support
  let base1 : Finset (J →₀ ℕ) := (supp.finsupp fun _ => Finset.range (Finsupp.degree (n + Finsupp.single a 1) + 1)).filter
    (fun m => Finsupp.degree m = Finsupp.degree (n + Finsupp.single a 1))
  let base0 : Finset (J →₀ ℕ) := (supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
    (fun m => Finsupp.degree m = Finsupp.degree n)
  have hLHS : ((fourierLeftBulkCoefficient deg a n : ℤ) : ℂ) •
      ∑ m ∈ base1, (W m).coeff (n + Finsupp.single a 1) • f m =
      ∑ m ∈ base1, (DL (W m)).coeff n • f m := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_smul, ← hDL_coeff (W m) n]
  change ∑ m ∈ base1, ((fourierLeftBulkCoefficient deg a n : ℤ) : ℂ) • ((W m).coeff (n + Finsupp.single a 1) • f m) = _
  rw [← Finset.smul_sum, hLHS]
  simp_rw [fun m => hDL_word (Finsupp.degree m) m rfl, superCoeff_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [finiteSliceRestrictionCoefficient_def, Finset.smul_sum]
  change ∑ m ∈ base1, _ = ∑ m' ∈ base0, c a α • ((W m').coeff n •
    (((fourierLeftBulkCoefficient theta α m' : ℤ) : ℂ) • f (m' + Finsupp.single α 1)))
  have hdeg_succ : Finsupp.degree (n + Finsupp.single a 1) = Finsupp.degree n + 1 := by
    rw [map_add, Finsupp.degree_single]
  have hα_supp : α ∈ supp := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hα⟩
  have htermL : ∀ m ∈ base1,
      (((c a α * (if 1 ≤ m α then
        ((fourierLeftBulkCoefficient theta α (m - Finsupp.single α 1) : ℤ) : ℂ) else 0)) •
          W (m - Finsupp.single α 1)).coeff n) • f m =
      if 1 ≤ m α then
        (c a α * ((fourierLeftBulkCoefficient theta α (m - Finsupp.single α 1) : ℤ) : ℂ) *
          (W (m - Finsupp.single α 1)).coeff n) • f m
      else 0 := by
    intro m _
    rw [SuperMvPowerSeries.coeff_smul, smul_eq_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl htermL, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun m => m - Finsupp.single α 1) (fun m' => m' + Finsupp.single α 1)
    ?_ ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter] at hm
    obtain ⟨hm1, hmα⟩ := hm
    rw [Finset.mem_filter, Finset.mem_finsupp_iff] at hm1 ⊢
    obtain ⟨⟨hsub, _⟩, hdegm⟩ := hm1
    have hdeg_sub : Finsupp.degree (m - Finsupp.single α 1) = Finsupp.degree n := by
      have hadd : (m - Finsupp.single α 1) + Finsupp.single α 1 = m := by
        ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases h : α = k
        · subst h; rw [ite_eq_left rfl]; omega
        · simp [h]
      have hd := congrArg Finsupp.degree hadd
      rw [map_add, Finsupp.degree_single] at hd; omega
    refine ⟨⟨fun k hk => hsub (by
      rw [Finsupp.mem_support_iff] at hk ⊢
      intro h0; apply hk; simp [h0]), fun k _ => Finset.mem_range.mpr ?_⟩, hdeg_sub⟩
    rw [← hdeg_sub]
    exact Nat.lt_succ_of_le (Finsupp.le_degree k _)
  · intro m' hm'
    rw [Finset.mem_filter]
    refine ⟨?_, by simp⟩
    rw [Finset.mem_filter, Finset.mem_finsupp_iff] at hm' ⊢
    obtain ⟨⟨hsub, _⟩, hdegm'⟩ := hm'
    have hdeg_add : Finsupp.degree (m' + Finsupp.single α 1) = Finsupp.degree (n + Finsupp.single a 1) := by
      rw [map_add, Finsupp.degree_single, hdegm', hdeg_succ]
    refine ⟨⟨fun k hk => ?_, fun k _ => Finset.mem_range.mpr ?_⟩, hdeg_add⟩
    · by_cases h : k = α
      · subst h; exact hα_supp
      · refine hsub ?_
        rw [Finsupp.mem_support_iff] at hk ⊢
        simp [Finsupp.add_apply, Ne.symm h] at hk
        exact hk
    · rw [← hdeg_add]
      exact Nat.lt_succ_of_le (Finsupp.le_degree k _)
  · intro m hm
    rw [Finset.mem_filter] at hm
    ext k
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases h : α = k
    · subst h; rw [ite_eq_left rfl]; have := hm.2; omega
    · simp [h]
  · intro m' _
    ext k
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
    by_cases h : α = k
    · subst h; rw [ite_eq_left rfl]; omega
    · simp [h]
  · intro m hm
    rw [Finset.mem_filter] at hm
    have hadd : (m - Finsupp.single α 1) + Finsupp.single α 1 = m := by
      ext k; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases h : α = k
      · subst h; rw [ite_eq_left rfl]; have := hm.2; omega
      · simp [h]
    rw [hadd, smul_smul, smul_smul]
    congr 1; ring

/-- Finite-slice restriction intertwines Koszul-signed binary convolutions over `J` with
Koszul-signed binary convolutions over `K`. -/
theorem finiteSliceRestrictionCoefficient_koszulConv
    {K J M₁ M₂ M₃ : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃]
    (p : K → ZMod 2) (deg : K → ℤ) (theta : J → ℤ)
    (hp : ∀ i, Odd (deg i) ↔ p i = 1)
    (c : K → J →₀ ℂ) (hc : ∀ i j, c i j ≠ 0 → (Odd (theta j) ↔ p i = 1))
    (B : M₁ →ₗ[ℂ] M₂ →ₗ[ℂ] M₃)
    (f : (J →₀ ℕ) → M₁) (g : (J →₀ ℕ) → M₂) (n : K →₀ ℕ) :
    finiteSliceRestrictionCoefficient p c
      (fun m => if ∀ j, Odd (theta j) → m j ≤ 1 then
        ∑ u ∈ Finset.antidiagonal m,
          bulkKoszulSign theta (u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get •
            B (f u.1) (g u.2)
        else 0) n =
    if ∀ i, Odd (deg i) → n i ≤ 1 then
      ∑ v ∈ Finset.antidiagonal n,
        bulkKoszulSign deg (v.1.toMultiset.sort (· ≤ ·) ++ v.2.toMultiset.sort (· ≤ ·)).get •
          B (finiteSliceRestrictionCoefficient p c f v.1)
            (finiteSliceRestrictionCoefficient p c g v.2)
    else 0 := by
  have hsq_iff : ∀ u : K →₀ ℕ, OddSquarefree p u ↔ ∀ i, Odd (deg i) → u i ≤ 1 := fun u => by
    rw [TauCeti.oddSquarefree_iff]
    exact forall_congr' fun i => ⟨fun h hi => h ((hp i).mp hi), fun h hi => h ((hp i).mpr hi)⟩
  by_cases hn : ∀ i, Odd (deg i) → n i ≤ 1
  · rw [ite_eq_left hn]
    have hsq : OddSquarefree p n := (hsq_iff n).mpr hn
    let L (j : J) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
      ∑ i, (c i j) • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i
    let W (m : J →₀ ℕ) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
      ((m.support.sort (· ≤ ·)).map fun j => L j ^ m j).prod
    let supp : Finset J := Finset.univ.biUnion fun i => (c i).support
    let base (k : ℕ) : Finset (J →₀ ℕ) :=
      (supp.finsupp fun _ => Finset.range (k + 1)).filter (fun m => Finsupp.degree m = k)
    let allLe : Finset (J →₀ ℕ) :=
      (supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
        (fun m => Finsupp.degree m ≤ Finsupp.degree n)
    have hmem_base : ∀ (m : J →₀ ℕ) (u : K →₀ ℕ), (W m).coeff u ≠ 0 → m ∈ base (Finsupp.degree u) := by
      intro m u hne
      have hdeg : Finsupp.degree m = Finsupp.degree u := by
        have hx : ∀ j (v : K →₀ ℕ), (L j).coeff v ≠ 0 → v.sum (fun _ e => (e : ℤ) * 1) = 1 := by
          intro j v hv
          dsimp only [L] at hv
          rw [superCoeff_sum] at hv
          obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
          rw [SuperMvPowerSeries.coeff_smul] at hi
          have hv_eq : v = Finsupp.single i 1 := by
            by_contra hne'
            exact right_ne_zero_of_smul hi (SuperMvPowerSeries.coeff_X_ne hne')
          rw [hv_eq, Finsupp.sum_single_index (by simp)]; simp
        have hw := superLinearForms_prod_weight (fun _ : J => (1 : ℤ)) (fun _ : K => (1 : ℤ))
          L hx m (m.support.sort (· ≤ ·)) u hne
        have hL : (u.sum fun _ e => (e : ℤ) * 1) = ((Finsupp.degree u : ℕ) : ℤ) := by
          rw [Finsupp.degree_apply]; simp [Finsupp.sum]
        have hR : ((m.support.sort (· ≤ ·)).map fun j => (m j : ℤ) * 1).sum =
            ((Finsupp.degree m : ℕ) : ℤ) := by
          simp only [mul_one]
          rw [← List.sum_toFinset (fun j => (m j : ℤ)) (Finset.sort_nodup _ _),
            Finset.sort_toFinset, Finsupp.degree_apply]
          simp
        rw [hL, hR] at hw
        exact_mod_cast hw.symm
      have hsupp : m.support ⊆ supp := by
        intro j hj
        by_contra hnot
        have hcz : ∀ i, c i j = 0 := by
          intro i; by_contra hci
          exact hnot (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finsupp.mem_support_iff.mpr hci⟩)
        have hLj : L j = 0 := by simp [L, hcz]
        have hpow : L j ^ m j = 0 := by rw [hLj, zero_pow (Finsupp.mem_support_iff.mp hj)]
        have hmem : (0 : SuperMvPowerSeries p (AlgHom.id ℂ ℂ)) ∈
            ((m.support.sort (· ≤ ·)).map fun k => L k ^ m k) :=
          List.mem_map.mpr ⟨j, (Finset.mem_sort _).mpr hj, hpow⟩
        exact hne (by dsimp only [W]; rw [List.prod_eq_zero hmem, SuperMvPowerSeries.coeff_zero])
      rw [Finset.mem_filter, Finset.mem_finsupp_iff]
      refine ⟨⟨hsupp, fun j _ => Finset.mem_range.mpr ?_⟩, hdeg⟩
      rw [← hdeg]
      exact Nat.lt_succ_of_le (Finsupp.le_degree j m)
    have hW_zero_rep : ∀ m : J →₀ ℕ, (∃ j, Odd (theta j) ∧ 1 < m j) → W m = 0 := by
      rintro m ⟨j, hjodd, hlt⟩
      have hL2 : L j * L j = 0 := by
        have hXX : ∀ i k : K, (c i j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i) *
            (c k j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) k) =
            -((c k j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) k) *
             (c i j • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i)) := by
          intro i k
          by_cases hci : c i j = 0
          · simp [hci]
          · by_cases hck : c k j = 0
            · simp [hck]
            · have hi1 : p i = 1 := (hc i j hci).mp hjodd
              have hk1 : p k = 1 := (hc k j hck).mp hjodd
              rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
                mul_comm (c k j) (c i j),
                SuperMvPowerSeries.X_mul_X (par := p) (σ := AlgHom.id ℂ ℂ) i k,
                hi1, hk1, mul_one, uzpow_one]
              simp [Units.neg_smul, smul_neg]
        have hneg : L j * L j = -(L j * L j) := by
          dsimp only [L]
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_neg_distrib]
          simp_rw [← Finset.sum_neg_distrib]
          conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => hXX i k
        have h2 : L j * L j + L j * L j = 0 := by nth_rewrite 1 [hneg]; exact neg_add_cancel _
        refine SuperMvPowerSeries.ext (funext fun u => ?_)
        have hc0 := congrArg (fun g : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) => g.coeff u) h2
        rw [SuperMvPowerSeries.coeff_add, SuperMvPowerSeries.coeff_zero, ← two_mul] at hc0
        exact (mul_eq_zero.mp hc0).resolve_left two_ne_zero
      have hjmem : j ∈ m.support.sort (· ≤ ·) := by
        rw [Finset.mem_sort, Finsupp.mem_support_iff]; omega
      refine List.prod_eq_zero (List.mem_map.mpr ⟨j, hjmem, ?_⟩)
      obtain ⟨k, hk⟩ : ∃ k, m j = 2 + k := ⟨m j - 2, by omega⟩
      rw [hk, pow_add, pow_two, hL2, zero_mul]
    have hRes : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (h : (J →₀ ℕ) → M) (u : K →₀ ℕ),
        Finsupp.degree u ≤ Finsupp.degree n →
        finiteSliceRestrictionCoefficient p c h u = ∑ m ∈ allLe, (W m).coeff u • h m := by
      intro M _ _ h u hu
      rw [finiteSliceRestrictionCoefficient_def]
      refine Finset.sum_subset (fun m hm => ?_) (fun m _ hnot => ?_)
      · rw [Finset.mem_filter, Finset.mem_finsupp_iff] at hm ⊢
        refine ⟨⟨hm.1.1, fun j hj => Finset.mem_range.mpr ?_⟩, hm.2 ▸ hu⟩
        have := Finset.mem_range.mp (hm.1.2 j hj); omega
      · have h0 : (W m).coeff u = 0 := by
          by_contra hne; exact hnot (hmem_base m u hne)
        rw [h0, zero_smul]
    have hRHS : (∑ v ∈ Finset.antidiagonal n,
        bulkKoszulSign deg (v.1.toMultiset.sort (· ≤ ·) ++ v.2.toMultiset.sort (· ≤ ·)).get •
          B (finiteSliceRestrictionCoefficient p c f v.1)
            (finiteSliceRestrictionCoefficient p c g v.2)) =
        ∑ m₁ ∈ allLe, ∑ m₂ ∈ allLe,
          ((W m₁ * W m₂).coeff n) • B (f m₁) (g m₂) := by
      have hstep : ∀ v ∈ Finset.antidiagonal n,
          bulkKoszulSign deg (v.1.toMultiset.sort (· ≤ ·) ++ v.2.toMultiset.sort (· ≤ ·)).get •
            B (finiteSliceRestrictionCoefficient p c f v.1)
              (finiteSliceRestrictionCoefficient p c g v.2) =
          ∑ m₁ ∈ allLe, ∑ m₂ ∈ allLe,
            (((-1 : ℤˣ) ^ koszulExponent p v.1 v.2) • ((W m₁).coeff v.1 * (W m₂).coeff v.2)) •
              B (f m₁) (g m₂) := by
        intro v hv
        have hv_add : v.1 + v.2 = n := Finset.mem_antidiagonal.mp hv
        have hd1 : Finsupp.degree v.1 ≤ Finsupp.degree n := by rw [← hv_add, map_add]; omega
        have hd2 : Finsupp.degree v.2 ≤ Finsupp.degree n := by rw [← hv_add, map_add]; omega
        rw [hRes f v.1 hd1, map_sum, LinearMap.sum_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m₁ _ => ?_
        rw [hRes g v.2 hd2, map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [map_smul, bulkKoszulSign_sort_append, bulkCrossExp_eq_koszulExponent deg p hp,
          ← Int.cast_smul_eq_zsmul ℂ, smul_smul, smul_smul]
        congr 1
        rcases Nat.even_or_odd (koszulExponent p v.1 v.2) with ⟨k, hk⟩ | ⟨k, hk⟩
        · rw [hk, ← two_mul, pow_mul, pow_mul]; simp
        · rw [hk, pow_succ, pow_succ, pow_mul, pow_mul]; simp [Units.neg_smul]
      rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m₂ _ => ?_
      rw [← Finset.sum_smul, ← superCoeff_mul (W m₁) (W m₂) hsq]
    rw [hRHS]
    have hmul_term : ∀ m₁ ∈ allLe, ∀ m₂ ∈ allLe,
        ((W m₁ * W m₂).coeff n) • B (f m₁) (g m₂) =
        (W (m₁ + m₂)).coeff n •
          (bulkKoszulSign theta (m₁.toMultiset.sort (· ≤ ·) ++ m₂.toMultiset.sort (· ≤ ·)).get •
            B (f m₁) (g m₂)) := by
      intro m₁ _ m₂ _
      rw [sliceLinearWord_mul p theta c hc m₁ m₂, ← Int.cast_smul_eq_zsmul ℂ,
        SuperMvPowerSeries.coeff_smul, smul_eq_mul, mul_comm, ← smul_smul,
        Int.cast_smul_eq_zsmul ℂ]
    have hRHS2 : (∑ m₁ ∈ allLe, ∑ m₂ ∈ allLe, ((W m₁ * W m₂).coeff n) • B (f m₁) (g m₂)) =
        ∑ m ∈ base (Finsupp.degree n), (W m).coeff n •
          ∑ u ∈ Finset.antidiagonal m,
            bulkKoszulSign theta (u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get •
              B (f u.1) (g u.2) := by
      rw [Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ => hmul_term m₁ hm₁ m₂ hm₂]
      rw [← Finset.sum_product']
      have hRHS_expand :
          (∑ m ∈ base (Finsupp.degree n), (W m).coeff n •
            ∑ u ∈ Finset.antidiagonal m,
              bulkKoszulSign theta (u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get •
                B (f u.1) (g u.2)) =
          ∑ x ∈ (base (Finsupp.degree n)).sigma Finset.antidiagonal,
            (W x.1).coeff n •
              (bulkKoszulSign theta (x.2.1.toMultiset.sort (· ≤ ·) ++ x.2.2.toMultiset.sort (· ≤ ·)).get •
                B (f x.2.1) (g x.2.2)) := by
        rw [Finset.sum_sigma]
        refine Finset.sum_congr rfl fun m _ => Finset.smul_sum
      rw [hRHS_expand]
      have hfilt : (∑ x ∈ allLe ×ˢ allLe,
          (W (x.1 + x.2)).coeff n •
            (bulkKoszulSign theta (x.1.toMultiset.sort (· ≤ ·) ++ x.2.toMultiset.sort (· ≤ ·)).get •
              B (f x.1) (g x.2))) =
          ∑ x ∈ (allLe ×ˢ allLe).filter (fun x => x.1 + x.2 ∈ base (Finsupp.degree n)),
            (W (x.1 + x.2)).coeff n •
              (bulkKoszulSign theta (x.1.toMultiset.sort (· ≤ ·) ++ x.2.toMultiset.sort (· ≤ ·)).get •
                B (f x.1) (g x.2)) := by
        refine (Finset.sum_filter_of_ne fun x _ hne => ?_).symm
        by_contra hnot
        apply hne
        have h0 : (W (x.1 + x.2)).coeff n = 0 := by
          by_contra hw; exact hnot (hmem_base (x.1 + x.2) n hw)
        rw [h0, zero_smul]
      rw [hfilt]
      refine Finset.sum_nbij' (fun x => ⟨x.1 + x.2, x⟩) (fun y => y.2) ?_ ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_filter] at hx
        exact Finset.mem_sigma.mpr ⟨hx.2, Finset.mem_antidiagonal.mpr rfl⟩
      · intro y hy
        rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
        obtain ⟨hy1, hy2⟩ := hy
        rw [Finset.mem_filter, Finset.mem_finsupp_iff] at hy1
        have hall : ∀ u v : J →₀ ℕ, u + v = y.1 → u ∈ allLe := by
          intro u v huv
          rw [Finset.mem_filter, Finset.mem_finsupp_iff]
          have hdu : Finsupp.degree u ≤ Finsupp.degree n := by
            have hd := congrArg Finsupp.degree huv
            rw [map_add, hy1.2] at hd; omega
          refine ⟨⟨fun j hj => hy1.1.1 (by
            rw [Finsupp.mem_support_iff] at hj ⊢
            intro h0
            have hsum := congrArg (fun x : J →₀ ℕ => x j) huv
            rw [Finsupp.add_apply, h0] at hsum; omega),
            fun j _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (le_trans (Finsupp.le_degree j u) hdu))⟩, hdu⟩
        rw [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hall y.2.1 y.2.2 hy2, hall y.2.2 y.2.1 (add_comm y.2.1 y.2.2 ▸ hy2)⟩, ?_⟩
        rw [hy2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_finsupp_iff.mpr hy1.1, hy1.2⟩
      · intro _ _; rfl
      · intro y hy
        rw [Finset.mem_sigma, Finset.mem_antidiagonal] at hy
        ext <;> simp [hy.2]
      · intro _ _; rfl
    rw [hRHS2, finiteSliceRestrictionCoefficient_def]
    refine Finset.sum_congr rfl fun m _ => ?_
    by_cases hm : ∀ j, Odd (theta j) → m j ≤ 1
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm, smul_zero]
      push Not at hm
      have h0 : W m = 0 := hW_zero_rep m hm
      rw [h0, SuperMvPowerSeries.coeff_zero, zero_smul]
  · rw [ite_eq_right hn]
    refine finiteSliceRestrictionCoefficient_eq_zero_of_not_oddSquarefree p c _ n ?_
    rwa [hsq_iff]

end HodgeAtoms
