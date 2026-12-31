module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.word_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.structure_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.correlator_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.correlator_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.bounded_prodlist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.parity_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.word_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical BigOperators

namespace HodgeAtoms.BlowupCoefficientRings

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

set_option quotPrecheck false

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

/-- Every filtration ideal of an actual cone-bulk structure on a supercommutative algebra is
two-sided. -/
theorem filtration_isTwoSided_of_actualConeBulk
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading] [SupercommutativeAlgebra A grading]
    (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
    (hstruct : IsActualConeBulkStructure data e grading 𝒜 F) (m : ℕ) :
    (F m).IsTwoSided := by
  refine ⟨fun {x} b hx => ?_⟩
  rw [← DirectSum.sum_support_decompose grading x, ← DirectSum.sum_support_decompose grading b,
    Finset.sum_mul]
  refine Ideal.sum_mem (F m) fun i _ => ?_
  rw [Finset.mul_sum]
  refine Ideal.sum_mem (F m) fun j _ => ?_
  have hxi : ((DirectSum.decompose grading x i : grading i) : A) ∈ F m :=
    hstruct.decompose_mem data e grading 𝒜 F m x hx i
  have hcomm := hstruct.supercommute data e grading 𝒜 F i.2 j.2
    ((DirectSum.decompose grading x i : grading i) : A)
    ((DirectSum.decompose grading b j : grading j) : A)
    (hstruct.grading_le data e grading 𝒜 F i.1 i.2 _ (SetLike.coe_mem (DirectSum.decompose grading x i)))
    (hstruct.grading_le data e grading 𝒜 F j.1 j.2 _ (SetLike.coe_mem (DirectSum.decompose grading b j)))
  rw [hcomm]
  exact Ideal.mul_mem_left (F m) _ (Ideal.mul_mem_left (F m) _ hxi)

/-- The sorted power product of non-unit, non-divisor coordinates `u'` equals `superMonomial` of
the extended profile. -/
theorem monomial_uPrime_eq_superMonomial
    {A ι : Type*} [Ring A] [Algebra ℂ A] [Fintype ι] [LinearOrder ι]
    (l₀ : ι) (deg : ι → ℕ)
    (u' : {l : ι // l ≠ l₀ ∧ (deg l : ℤ) ≠ 2} → A)
    (u_split : ι → A)
    (hu : ∀ l : {l : ι // l ≠ l₀ ∧ (deg l : ℤ) ≠ 2}, u_split l.1 = u' l)
    (P : {l : ι // l ≠ l₀ ∧ (deg l : ℤ) ≠ 2} → ℕ) :
    (((Finset.univ : Finset {l : ι // l ≠ l₀ ∧ (deg l : ℤ) ≠ 2}).sort (· ≤ ·)).map
        (fun l => (u' l) ^ (P l))).prod =
      superMonomial u_split
        (Finsupp.equivFunOnFinite.symm fun l =>
          if hl : l ≠ l₀ ∧ (deg l : ℤ) ≠ 2 then P ⟨l, hl⟩ else 0) := by
  let J' := {l : ι // l ≠ l₀ ∧ (deg l : ℤ) ≠ 2}
  let extP : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l =>
    if hl : l ≠ l₀ ∧ (deg l : ℤ) ≠ 2 then P ⟨l, hl⟩ else 0
  let L1 : List ι := ((Finset.univ : Finset J').sort (· ≤ ·)).flatMap
    fun l => List.replicate (P l) l.1
  have hprod : (((Finset.univ : Finset J').sort (· ≤ ·)).map
      (fun l => (u' l) ^ (P l))).prod = (L1.map u_split).prod := by
    have hstep : ∀ (ls : List J'),
        (ls.map fun l => (u' l) ^ (P l)).prod =
          ((ls.flatMap fun l => List.replicate (P l) l.1).map u_split).prod := by
      intro ls
      induction ls with
      | nil => simp
      | cons a rest ih =>
        rw [List.map_cons, List.prod_cons, List.flatMap_cons, List.map_append, List.prod_append,
          List.map_replicate, List.prod_replicate, hu a, ih]
    exact hstep _
  have hL1_sorted : L1.Pairwise (· ≤ ·) := by
    have hsort : ((Finset.univ : Finset J').sort (· ≤ ·)).Pairwise (· ≤ ·) :=
      Finset.pairwise_sort _ _
    have hgen : ∀ (ls : List J'), ls.Pairwise (· ≤ ·) →
        (ls.flatMap fun l => List.replicate (P l) l.1).Pairwise (· ≤ ·) := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons a rest ih =>
        obtain ⟨ha, hrest⟩ := List.pairwise_cons.mp hls
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hrest, ?_⟩
        intro x hx y hy
        have hx' : x = a.1 := List.eq_of_mem_replicate hx
        obtain ⟨b, hb, hy'⟩ := List.mem_flatMap.mp hy
        have hy'' : y = b.1 := List.eq_of_mem_replicate hy'
        rw [hx', hy'']
        exact ha b hb
    exact hgen _ hsort
  have hL1_count : ∀ i : ι, L1.count i = extP i := by
    intro i
    have hgen : ∀ (ls : List J'),
        (ls.flatMap fun l => List.replicate (P l) l.1).count i =
          (ls.map fun l => if l.1 = i then P l else 0).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons a rest ih =>
        rw [List.flatMap_cons, List.count_append, List.map_cons, List.sum_cons, ih]
        congr 1
        by_cases h : a.1 = i
        · subst h; simp
        · simp [List.count_replicate, h]
    rw [hgen]
    have hsum_eq : (((Finset.univ : Finset J').sort (· ≤ ·)).map
        fun l => if l.1 = i then P l else 0).sum =
        ∑ l : J', if l.1 = i then P l else 0 := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq, Finset.sum_eq_multiset_sum]
    rw [hsum_eq]
    change (∑ l : J', if l.1 = i then P l else 0) =
      if hi : i ≠ l₀ ∧ (deg i : ℤ) ≠ 2 then P ⟨i, hi⟩ else 0
    by_cases hi : i ≠ l₀ ∧ (deg i : ℤ) ≠ 2
    · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i, hi⟩]
      · simp
      · intro b _ hb
        have hne : b.1 ≠ i := fun h => hb (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_right hi]
      refine Finset.sum_eq_zero fun b _ => ?_
      have hne : b.1 ≠ i := fun h => hi (h ▸ b.2)
      simp [hne]
  have hL1_eq : L1 = extP.toMultiset.sort (· ≤ ·) := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ => le_antisymm) hL1_sorted (Multiset.pairwise_sort _ _) ?_
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    ext i
    rw [Multiset.coe_count, hL1_count i, Finsupp.count_toMultiset]
  rw [hprod, hL1_eq, ← superMonomial_def]

/-- Uniform bounds on the curve weight, divisor degree, and Laurent exponent of the curve class
in any nonzero block decomposition summing to `((val β, k), E ν)`. -/
theorem curve_block_degree_bound
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt db)
    (hwt_pos : ∀ m : M, m ≠ 0 → 0 < wt m)
    (hwt_fin : ∀ B : ℝ, {m : M | wt m < B}.Finite)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
      (_ : IsActualConeBulkStructure data e grading 𝒜 F)
      {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
      (val : M → Λ) (_ : Function.Injective val) (_ : ∀ x y : M, val (x + y) = val x + val y)
      (enum : J ≃ {a : ℕ // 0 < a})
      (E : BulkIndex[db] → J →₀ ℕ)
      (_ : ∀ ν, E ν = ν.1.sum (fun n k => Finsupp.single (enum.symm n.val) k) +
        ∑ n ∈ ν.2, Finsupp.single (enum.symm n.val) 1)
      {ι : Type} [Fintype ι] [LinearOrder ι] (l₀ : ι) (deg : ι → ℕ)
      (_ : ∀ l : ι, l ≠ l₀ → deg l ≠ 0)
      (u_split : ι → A)
      (_ : ∀ l : ι, l ≠ l₀ → deg l = 2 → coneBulkCoefficient data 0 (0, ∅) (e (u_split l)) = 0)
      (_ : ∀ l : ι, l ≠ l₀ → deg l ≠ 2 →
        u_split l ∈ grading (2 - (deg l : ℤ), ((deg l : ℤ) : ZMod 2)))
      (X_fam : (Λ × ℤ) × (J →₀ ℕ) → ℂ)
      (_ : ∀ (l : Λ) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → X_fam ((l, k), m) = 0)
      (_ : ∀ (β : M) (m : J →₀ ℕ), ∃ b : ℤ, ∀ k < b, X_fam ((val β, k), m) = 0)
      (Y_fam : ℕ → (Λ × ℤ) × (J →₀ ℕ) → ℂ)
      (_ : ∀ (n : ℕ) (l : Λ) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → Y_fam n ((l, k), m) = 0)
      (_ : ∀ (β : M) (m : J →₀ ℕ), ∃ b : ℤ, ∀ k < b, ∀ n : ℕ, Y_fam n ((val β, k), m) = 0)
      (U_fam : ι → (Λ × ℤ) × (J →₀ ℕ) → ℂ)
      (_ : ∀ (i : ι) (l : Λ) (k : ℤ) (m : J →₀ ℕ), l ∉ Set.range val → U_fam i ((l, k), m) = 0)
      (_ : ∀ (i : ι) (β : M) (m : J →₀ ℕ), ∃ b : ℤ, ∀ k < b, U_fam i ((val β, k), m) = 0)
      (_ : ∀ (i : ι) (k' : ℤ), i ≠ l₀ → U_fam i ((val 0, k'), 0) ≠ 0 →
        laur.presentation.coefficient 0 k' (coneBulkCoefficient data 0 (0, ∅) (e (u_split i))) ≠ 0)
      (β : M) (k : ℤ) (ν : BulkIndex[db]),
      ∃ (R_max : ℕ) (K_max : ℤ),
        ∀ (βd : M) (kd : ℤ) (n : ℕ) (ψ φ : (Λ × ℤ) × (J →₀ ℕ))
          (P₁ : ι →₀ ℕ) (Λ₁ : List ((Λ × ℤ) × (J →₀ ℕ))),
          P₁ l₀ = 0 →
          (∀ l, Odd (deg l) → P₁ l ≤ 1) →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
          ((val βd, kd), (0 : J →₀ ℕ)) + ψ + φ + Λ₁.sum = ((val β, k), E ν) →
          Y_fam n ψ ≠ 0 →
          X_fam φ ≠ 0 →
          ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => U_fam p.2 p.1).prod ≠ 0 →
          wt βd ≤ wt β ∧
            (P₁.sum fun l c => if l ≠ l₀ ∧ deg l = 2 then c else 0) ≤ R_max ∧
            kd ≤ K_max := by
  let := laur.commRing
  let := laur.algebra
  intro e grading 𝒜 F hstruct Λ J _ _ val hval hvadd enum E hE ι _ _ l₀ deg hdeg0 u_split
    hdiv_zero hnondiv_gr X_fam hX0 hXbd Y_fam hY0 hYbd U_fam hU0 hUbd hU_const β k ν
  have hwt_nonneg : ∀ m : M, 0 ≤ wt m := fun m => by
    by_cases hm : m = 0
    · subst hm; simp
    · exact le_of_lt (hwt_pos m hm)
  have hval0 : val 0 = 0 := by
    have h := hvadd 0 0
    rw [add_zero] at h
    exact add_left_cancel (a := val 0) (by simpa using h.symm)
  -- Finite set of curve classes of weight ≤ wt β
  have hSM_fin : {m : M | wt m ≤ wt β}.Finite :=
    (hwt_fin (wt β + 1)).subset fun m (hm : wt m ≤ wt β) =>
      (lt_of_le_of_lt hm (lt_add_one _) : wt m < wt β + 1)
  let S_M : Finset M := hSM_fin.toFinset
  have hSM_mem : ∀ m : M, wt m ≤ wt β → m ∈ S_M := fun m hm =>
    (Set.Finite.mem_toFinset _).mpr hm
  -- Positive lower bound ε on nonzero weights in S_M
  let S_pos : Finset M := S_M.filter (· ≠ 0)
  obtain ⟨ε, hε_pos, hε_le⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ m ∈ S_M, m ≠ 0 → ε ≤ wt m := by
    by_cases hne : S_pos.Nonempty
    · obtain ⟨m₀, hm₀, hmin⟩ := S_pos.exists_min_image wt hne
      refine ⟨wt m₀, hwt_pos m₀ (Finset.mem_filter.mp hm₀).2, fun m hm hm0 =>
        hmin m (Finset.mem_filter.mpr ⟨hm, hm0⟩)⟩
    · refine ⟨1, zero_lt_one, fun m hm hm0 =>
        absurd ⟨m, Finset.mem_filter.mpr ⟨hm, hm0⟩⟩ hne⟩
  let deg_m : ℕ := (E ν).sum (fun _ c => c)
  let R_wt : ℕ := Nat.floor (wt β / ε)
  let R_max : ℕ := R_wt + deg_m
  -- Finite set of `m' ≤ E ν` (as antidiagonal projections)
  let S_m : Finset (J →₀ ℕ) := (Finset.antidiagonal (E ν)).image Prod.fst
  have hSm_mem : ∀ m₁ m₂ : J →₀ ℕ, m₁ + m₂ = E ν → m₁ ∈ S_m := fun m₁ m₂ h =>
    Finset.mem_image.mpr ⟨(m₁, m₂), Finset.mem_antidiagonal.mpr h, rfl⟩
  -- Global lower bound B_min ≤ 0 for X_fam, Y_fam, and U_fam over S_M × S_m
  choose bX hbX using hXbd
  choose bY hbY using hYbd
  choose bU hbU using hUbd
  let B_set : Finset ℤ :=
    insert 0 (
      (S_M ×ˢ S_m).image (fun p => bX p.1 p.2) ∪
      (S_M ×ˢ S_m).image (fun p => bY p.1 p.2) ∪
      (Finset.univ ×ˢ (S_M ×ˢ S_m)).image (fun p => bU p.1 p.2.1 p.2.2))
  let B_min : ℤ := B_set.min' (Finset.insert_nonempty 0 _)
  have hB_le_0 : B_min ≤ 0 := Finset.min'_le B_set 0 (Finset.mem_insert_self 0 _)
  have hB_le_X : ∀ m ∈ S_M, ∀ e' ∈ S_m, B_min ≤ bX m e' := fun m hm e' he' =>
    Finset.min'_le B_set _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(m, e'), Finset.mem_product.mpr ⟨hm, he'⟩, rfl⟩))))
  have hB_le_Y : ∀ m ∈ S_M, ∀ e' ∈ S_m, B_min ≤ bY m e' := fun m hm e' he' =>
    Finset.min'_le B_set _ (Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(m, e'), Finset.mem_product.mpr ⟨hm, he'⟩, rfl⟩))))
  have hB_le_U : ∀ (i : ι), ∀ m ∈ S_M, ∀ e' ∈ S_m, B_min ≤ bU i m e' := fun i m hm e' he' =>
    Finset.min'_le B_set _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(i, (m, e')),
          Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_product.mpr ⟨hm, he'⟩⟩, rfl⟩)))
  let K_max : ℤ := k - ((2 + R_max + Fintype.card ι : ℕ) : ℤ) * B_min
  refine ⟨R_max, K_max, ?_⟩
  intro βd kd n ψ φ P₁ Λ₁ hP0 hPodd hlen hsum hYne hXne hUne
  -- Each block in ψ, φ, Λ₁ has its first coordinate in `Set.range val`
  have hψ_rng : ψ.1.1 ∈ Set.range val := by
    by_contra h; exact hYne (hY0 n ψ.1.1 ψ.1.2 ψ.2 h)
  have hφ_rng : φ.1.1 ∈ Set.range val := by
    by_contra h; exact hXne (hX0 φ.1.1 φ.1.2 φ.2 h)
  rcases hψ_rng with ⟨βψ, hβψ⟩
  rcases hφ_rng with ⟨βφ, hβφ⟩
  -- Pull back each entry of `Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))`
  let Z : List (((Λ × ℤ) × (J →₀ ℕ)) × ι) := Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))
  have hZ_ne : ∀ p ∈ Z, U_fam p.2 p.1 ≠ 0 := fun p hp h0 =>
    hUne (List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, h0⟩))
  have hZ_rng : ∀ p ∈ Z, p.1.1.1 ∈ Set.range val := fun p hp => by
    by_contra h; exact hZ_ne p hp (hU0 p.2 p.1.1.1 p.1.1.2 p.1.2 h)
  -- Helper: pull back a list of elements in `Set.range val`
  have hpull : ∀ (ls : List ((Λ × ℤ) × (J →₀ ℕ))),
      (∀ b ∈ ls, b.1.1 ∈ Set.range val) →
      ∃ (βs : List M) (hβlen : βs.length = ls.length),
        (∀ a : Fin ls.length, val (βs.get (Fin.cast hβlen.symm a)) = (ls.get a).1.1) ∧
        val βs.sum = ls.sum.1.1 := by
    intro ls
    induction ls with
    | nil =>
      intro _
      exact ⟨[], rfl, fun a => Fin.elim0 a, hval0⟩
    | cons b rest ih =>
      intro h
      obtain ⟨βb, hβb⟩ := h b (List.mem_cons_self ..)
      obtain ⟨βs, hlen_s, hget_s, hsum_s⟩ := ih (fun x hx => h x (List.mem_cons_of_mem b hx))
      refine ⟨βb :: βs, by simp [hlen_s], fun a => ?_, ?_⟩
      · refine Fin.cases ?_ (fun a' => ?_) a
        · exact hβb
        · exact hget_s a'
      · rw [List.sum_cons, hvadd, hβb, hsum_s]; rfl
  have hΛ_rng : ∀ b ∈ Λ₁, b.1.1 ∈ Set.range val := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hb
    have hmem : (Λ₁[a], (P₁.toMultiset.sort (· ≤ ·))[a]'(by omega)) ∈ Z := by
      have haZ : a < Z.length := by simp [Z, hlen, ha]
      have hget : Z[a] = (Λ₁[a], (P₁.toMultiset.sort (· ≤ ·))[a]'(by omega)) := by
        simp [Z]
      rw [← hget]
      exact List.getElem_mem haZ
    exact hZ_rng _ hmem
  obtain ⟨βs, hβs_len, hβs_get, hβs_sum⟩ := hpull Λ₁ hΛ_rng
  -- Total M-sum equation: βd + βψ + βφ + βs.sum = β
  have hβ_tot : βd + βψ + βφ + βs.sum = β := hval <| by
    rw [hvadd, hvadd, hvadd, hβψ, hβφ, hβs_sum]
    have h1 := congrArg (fun s : (Λ × ℤ) × (J →₀ ℕ) => s.1.1) hsum
    simpa using h1
  -- Total J-sum equation: ψ.2 + φ.2 + Λ₁.sum.2 = E ν
  have hm_tot : ψ.2 + φ.2 + Λ₁.sum.2 = E ν := by
    have h1 := congrArg Prod.snd hsum
    simpa using h1
  -- Total ℤ-sum equation: kd + ψ.1.2 + φ.1.2 + Λ₁.sum.1.2 = k
  have hk_tot : kd + ψ.1.2 + φ.1.2 + Λ₁.sum.1.2 = k := by
    have h1 := congrArg (fun s : (Λ × ℤ) × (J →₀ ℕ) => s.1.2) hsum
    simpa using h1
  -- Weight of each piece ≤ wt β
  have hwt_sum : wt βd + wt βψ + wt βφ + (βs.map wt).sum = wt β := by
    have h1 := congrArg wt hβ_tot
    rw [map_add, map_add, map_add, map_list_sum] at h1
    exact h1
  have hwt_βs_nn : 0 ≤ (βs.map wt).sum :=
    List.sum_nonneg fun x hx => by obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx; exact hwt_nonneg m
  have hwt_d : wt βd ≤ wt β := by
    linarith [hwt_nonneg βψ, hwt_nonneg βφ, hwt_βs_nn]
  have hwt_ψ : wt βψ ≤ wt β := by
    linarith [hwt_nonneg βd, hwt_nonneg βφ, hwt_βs_nn]
  have hwt_φ : wt βφ ≤ wt β := by
    linarith [hwt_nonneg βd, hwt_nonneg βψ, hwt_βs_nn]
  have hwt_each : ∀ a : Fin Λ₁.length, wt (βs.get (Fin.cast hβs_len.symm a)) ≤ wt β := by
    intro a
    have hmem : wt (βs.get (Fin.cast hβs_len.symm a)) ∈ βs.map wt :=
      List.mem_map.mpr ⟨_, List.get_mem _ _, rfl⟩
    have hle : wt (βs.get (Fin.cast hβs_len.symm a)) ≤ (βs.map wt).sum :=
      List.single_le_sum (fun x hx => by
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hx; exact hwt_nonneg m) _ hmem
    linarith [hwt_nonneg βd, hwt_nonneg βψ, hwt_nonneg βφ]
  -- Count of nonzero-weight indices in Λ₁ is ≤ R_wt
  let idx_nzβ : Finset (Fin Λ₁.length) :=
    Finset.univ.filter fun a => βs.get (Fin.cast hβs_len.symm a) ≠ 0
  have hcard_nzβ : idx_nzβ.card ≤ R_wt := by
    have hsum_le : ∑ a ∈ idx_nzβ, ε ≤ (βs.map wt).sum := by
      calc ∑ a ∈ idx_nzβ, ε
          ≤ ∑ a ∈ idx_nzβ, wt (βs.get (Fin.cast hβs_len.symm a)) :=
            Finset.sum_le_sum fun a ha =>
              hε_le _ (hSM_mem _ (hwt_each a)) (Finset.mem_filter.mp ha).2
        _ ≤ ∑ a : Fin Λ₁.length, wt (βs.get (Fin.cast hβs_len.symm a)) :=
            Finset.sum_le_univ_sum_of_nonneg fun a => hwt_nonneg _
        _ = (βs.map wt).sum := by
            rw [← List.sum_ofFn]
            congr 1
            apply List.ext_getElem (by simp [hβs_len])
            intro i hi1 hi2
            simp [List.getElem_ofFn]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hle_wt : (idx_nzβ.card : ℝ) * ε ≤ wt β := by
      linarith [hwt_nonneg βd, hwt_nonneg βψ, hwt_nonneg βφ]
    exact Nat.le_floor ((le_div_iff₀ hε_pos).mpr hle_wt)
  -- Count of nonzero-bulk-monomial indices in Λ₁ is ≤ deg_m
  let idx_nzm : Finset (Fin Λ₁.length) :=
    Finset.univ.filter fun a => (Λ₁.get a).2 ≠ 0
  have hcard_nzm : idx_nzm.card ≤ deg_m := by
    have hdeg_add : ∀ m₁ m₂ : J →₀ ℕ,
        (m₁ + m₂).sum (fun _ c => c) = m₁.sum (fun _ c => c) + m₂.sum (fun _ c => c) :=
      fun m₁ m₂ => Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
    have hdeg_list : ∀ ls : List ((Λ × ℤ) × (J →₀ ℕ)),
        ls.sum.2.sum (fun _ c => c) = (ls.map fun x => x.2.sum (fun _ c => c)).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons x rest ih =>
        rw [List.sum_cons, Prod.snd_add, hdeg_add, List.map_cons, List.sum_cons, ih]
    have hsum_ge : idx_nzm.card ≤ Λ₁.sum.2.sum (fun _ c => c) := by
      rw [hdeg_list]
      calc idx_nzm.card = ∑ _a ∈ idx_nzm, (1 : ℕ) := by simp
        _ ≤ ∑ a ∈ idx_nzm, (Λ₁.get a).2.sum (fun _ c => c) := by
            refine Finset.sum_le_sum fun a ha => ?_
            have hne : (Λ₁.get a).2 ≠ 0 := (Finset.mem_filter.mp ha).2
            obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hne
            have hjpos : 1 ≤ (Λ₁.get a).2 j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
            exact le_trans hjpos (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
        _ ≤ ∑ a : Fin Λ₁.length, (Λ₁.get a).2.sum (fun _ c => c) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
        _ = (Λ₁.map fun x => x.2.sum (fun _ c => c)).sum := by
            rw [← List.sum_ofFn]
            congr 1
            apply List.ext_getElem (by simp)
            intro i hi1 hi2
            simp [List.getElem_ofFn]
    have hle_tot : Λ₁.sum.2.sum (fun _ c => c) ≤ deg_m := by
      dsimp only [deg_m]
      rw [← hm_tot, hdeg_add]
      omega
    exact le_trans hsum_ge hle_tot
  -- Each index `a` corresponds to letter `ℓ a = (P₁.toMultiset.sort (· ≤ ·)).get (Fin.cast hlen.symm a)`
  let ℓ : Fin Λ₁.length → ι := fun a => (P₁.toMultiset.sort (· ≤ ·)).get (Fin.cast hlen.symm a)
  have hZ_at : ∀ a : Fin Λ₁.length, U_fam (ℓ a) (Λ₁.get a) ≠ 0 := by
    intro a
    have haZ : a.1 < Z.length := by simp [Z, hlen]
    have hget : Z[a.1] = (Λ₁.get a, ℓ a) := by simp [Z, ℓ]
    exact hZ_ne (Λ₁.get a, ℓ a) (hget ▸ List.getElem_mem haZ)
  have hℓ_ne0 : ∀ a : Fin Λ₁.length, ℓ a ≠ l₀ := by
    intro a heq
    have hmem : l₀ ∈ P₁.toMultiset.sort (· ≤ ·) := heq ▸ List.get_mem _ _
    rw [Multiset.mem_sort, Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hmem
    exact hmem hP0
  -- If `deg (ℓ a) = 2`, then `(βs a, (Λ₁.get a).2) ≠ (0, 0)` (so `a ∈ idx_nzβ ∪ idx_nzm`)
  have hdiv_mem : ∀ a : Fin Λ₁.length, deg (ℓ a) = 2 → a ∈ idx_nzβ ∪ idx_nzm := by
    intro a hdeg2
    by_contra hnot
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter] at hnot
    push Not at hnot
    have hβ0 : βs.get (Fin.cast hβs_len.symm a) = 0 := hnot.1 (Finset.mem_univ a)
    have hm0 : (Λ₁.get a).2 = 0 := hnot.2 (Finset.mem_univ a)
    have hval_a : (Λ₁.get a).1.1 = val 0 := by
      have := hβs_get a
      rw [hβ0] at this
      exact this.symm
    have hpt : Λ₁.get a = ((val 0, (Λ₁.get a).1.2), 0) :=
      Prod.ext (Prod.ext hval_a rfl) hm0
    have hne := hZ_at a
    rw [hpt] at hne
    have hcoeff_ne := hU_const (ℓ a) (Λ₁.get a).1.2 (hℓ_ne0 a) hne
    rw [hdiv_zero (ℓ a) (hℓ_ne0 a) hdeg2, map_zero] at hcoeff_ne
    exact hcoeff_ne rfl
  -- Hence divisor degree of P₁ is ≤ R_max
  have hdiv_sum_eq : (P₁.sum fun l c => if l ≠ l₀ ∧ deg l = 2 then c else 0) =
      (Finset.univ.filter fun a : Fin Λ₁.length => deg (ℓ a) = 2).card := by
    have hcount : ∀ l : ι, (Finset.univ.filter fun a : Fin Λ₁.length => ℓ a = l).card = P₁ l := by
      intro l
      have h1 : (Finset.univ.filter fun a : Fin Λ₁.length => ℓ a = l).card =
          (List.ofFn ℓ).count l := by
        rw [List.count_ofFn]
      have h2 : List.ofFn ℓ = P₁.toMultiset.sort (· ≤ ·) := by
        apply List.ext_getElem (by simp [hlen])
        intro i hi1 hi2
        simp [ℓ, List.getElem_ofFn]
      rw [h1, h2, ← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]
    calc (P₁.sum fun l c => if l ≠ l₀ ∧ deg l = 2 then c else 0)
        = ∑ l ∈ P₁.support, if l ≠ l₀ ∧ deg l = 2 then P₁ l else 0 := rfl
      _ = ∑ l : ι, if l ≠ l₀ ∧ deg l = 2 then P₁ l else 0 := by
          refine Finset.sum_subset (Finset.subset_univ _) fun l _ hl => ?_
          rw [Finsupp.notMem_support_iff.mp hl]; simp
      _ = ∑ l : ι, if deg l = 2 then P₁ l else 0 := by
          refine Finset.sum_congr rfl fun l _ => ?_
          by_cases h0 : l = l₀
          · subst h0; simp [hP0]
          · simp [h0]
      _ = ∑ l ∈ Finset.univ.filter (fun l : ι => deg l = 2),
            (Finset.univ.filter fun a : Fin Λ₁.length => ℓ a = l).card := by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp [hcount]
      _ = (Finset.univ.filter fun a : Fin Λ₁.length => deg (ℓ a) = 2).card := by
          rw [← Finset.card_biUnion]
          · congr 1
            ext a
            simp
          · intro l₁ _ l₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro a ha1 ha2
            exact hne ((Finset.mem_filter.mp ha1).2.symm.trans (Finset.mem_filter.mp ha2).2)
  have hdiv_le : (P₁.sum fun l c => if l ≠ l₀ ∧ deg l = 2 then c else 0) ≤ R_max := by
    rw [hdiv_sum_eq]
    calc (Finset.univ.filter fun a : Fin Λ₁.length => deg (ℓ a) = 2).card
        ≤ (idx_nzβ ∪ idx_nzm).card :=
          Finset.card_le_card fun a ha => hdiv_mem a (Finset.mem_filter.mp ha).2
      _ ≤ idx_nzβ.card + idx_nzm.card := Finset.card_union_le _ _
      _ ≤ R_wt + deg_m := Nat.add_le_add hcard_nzβ hcard_nzm
  -- Bound `kd ≤ K_max`: split `Fin Λ₁.length` into Class B (`a ∈ idx_nzβ ∪ idx_nzm ∪ idx_deg1`) and Class A
  let idx_deg1 : Finset (Fin Λ₁.length) := Finset.univ.filter fun a => deg (ℓ a) = 1
  have hcard_deg1 : idx_deg1.card ≤ Fintype.card ι := by
    have hinj : Set.InjOn ℓ (idx_deg1 : Set (Fin Λ₁.length)) := by
      intro a₁ ha₁ a₂ ha₂ heq
      by_contra hne
      have hd1 : deg (ℓ a₁) = 1 := (Finset.mem_filter.mp (Finset.mem_coe.mp ha₁)).2
      have hodd : Odd (deg (ℓ a₁)) := by rw [hd1]; exact odd_one
      have hle1 := hPodd (ℓ a₁) hodd
      have hcnt : 2 ≤ (Finset.univ.filter fun a : Fin Λ₁.length => ℓ a = ℓ a₁).card := by
        have hsub : ({a₁, a₂} : Finset (Fin Λ₁.length)) ⊆
            Finset.univ.filter fun a => ℓ a = ℓ a₁ := by
          intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
          · rw [Finset.mem_singleton.mp ha]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
        calc 2 = ({a₁, a₂} : Finset (Fin Λ₁.length)).card := (Finset.card_pair hne).symm
          _ ≤ _ := Finset.card_le_card hsub
      have hcnt_eq : (Finset.univ.filter fun a : Fin Λ₁.length => ℓ a = ℓ a₁).card = P₁ (ℓ a₁) := by
        have h1 : (Finset.univ.filter fun a : Fin Λ₁.length => ℓ a = ℓ a₁).card =
            (List.ofFn ℓ).count (ℓ a₁) := by rw [List.count_ofFn]
        have h2 : List.ofFn ℓ = P₁.toMultiset.sort (· ≤ ·) := by
          apply List.ext_getElem (by simp [hlen])
          intro i hi1 hi2; simp [ℓ, List.getElem_ofFn]
        rw [h1, h2, ← Multiset.coe_count, Multiset.sort_eq, Finsupp.count_toMultiset]
      omega
    exact (Finset.card_le_card_of_injOn ℓ (fun _ _ => Finset.mem_univ _) hinj).trans
      (by simp)
  let idx_B : Finset (Fin Λ₁.length) := idx_nzβ ∪ idx_nzm ∪ idx_deg1
  have hcard_B : idx_B.card ≤ R_max + Fintype.card ι := by
    calc idx_B.card
        ≤ (idx_nzβ ∪ idx_nzm).card + idx_deg1.card := Finset.card_union_le _ _
      _ ≤ (idx_nzβ.card + idx_nzm.card) + idx_deg1.card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (R_wt + deg_m) + Fintype.card ι :=
          Nat.add_le_add (Nat.add_le_add hcard_nzβ hcard_nzm) hcard_deg1
  -- For `a ∉ idx_B`, `(Λ₁.get a).1.2 ≥ 0` (in fact `> 0`)!
  have hclassA_pos : ∀ a : Fin Λ₁.length, a ∉ idx_B → 0 ≤ (Λ₁.get a).1.2 := by
    intro a ha
    have hnot_β : βs.get (Fin.cast hβs_len.symm a) = 0 := by
      by_contra h; exact ha (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)))
    have hnot_m : (Λ₁.get a).2 = 0 := by
      by_contra h; exact ha (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)))
    have hnot_1 : deg (ℓ a) ≠ 1 := fun h =>
      ha (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩))
    have hnot_2 : deg (ℓ a) ≠ 2 := fun h =>
      ha (Finset.mem_union_left _ (hdiv_mem a h))
    have hnot_0 : deg (ℓ a) ≠ 0 := hdeg0 (ℓ a) (hℓ_ne0 a)
    have hge3 : 3 ≤ deg (ℓ a) := by omega
    have hval_a : (Λ₁.get a).1.1 = val 0 := by
      have := hβs_get a; rw [hnot_β] at this; exact this.symm
    have hpt : Λ₁.get a = ((val 0, (Λ₁.get a).1.2), 0) :=
      Prod.ext (Prod.ext hval_a rfl) hnot_m
    have hne := hZ_at a
    rw [hpt] at hne
    have hcoeff_ne := hU_const (ℓ a) (Λ₁.get a).1.2 (hℓ_ne0 a) hne
    have hgr := hnondiv_gr (ℓ a) (hℓ_ne0 a) hnot_2
    have hcomp : ∀ w : ℤ, w ≠ 2 - (deg (ℓ a) : ℤ) →
        degreewiseCompletionComponent data.quotData (e (u_split (ℓ a))) w = 0 :=
      ((((isActualConeBulkStructure_iff data e grading 𝒜 F).mp hstruct).1 _ _ _).mp hgr).1
    have hs_mem : coneBulkCoefficient data 0 (0, ∅) (e (u_split (ℓ a))) ∈
        laur.grading (2 - (deg (ℓ a) : ℤ)) := by
      have hdeg := coneBulkCoefficient_mem_of_degree data (2 - (deg (ℓ a) : ℤ))
        (e (u_split (ℓ a))) hcomp 0 (0, ∅)
      have h0 : (2 - (deg (ℓ a) : ℤ)) - degM 0 -
          (CountableSuperPolynomialAlgebra.monomialBidegree db (0, ∅)).1 =
          2 - (deg (ℓ a) : ℤ) := by
        simp [CountableSuperPolynomialAlgebra.monomialBidegree]
      rwa [h0] at hdeg
    have hdeg_eq : 2 - (deg (ℓ a) : ℤ) = (0 : ℕ) * 2 + (Λ₁.get a).1.2 * du := by
      by_contra hne_eq
      have h0 := laur.presentation.coefficient_eq_zero 0 (Λ₁.get a).1.2 (2 - (deg (ℓ a) : ℤ))
        ((laur.presentation.degreeEquiv (2 - (deg (ℓ a) : ℤ))).symm ⟨_, hs_mem⟩) hne_eq
      rw [LinearEquiv.apply_symm_apply] at h0
      exact hcoeff_ne h0
    simp only [Nat.cast_zero, zero_mul, zero_add] at hdeg_eq
    nlinarith
  -- For `a ∈ idx_B`, `(Λ₁.get a).1.2 ≥ B_min`
  have hSm_each : ∀ a : Fin Λ₁.length, (Λ₁.get a).2 ∈ S_m := by
    intro a
    have hsum_split : (Λ₁.get a).2 + ((Λ₁.eraseIdx a.1).sum.2 + ψ.2 + φ.2) = E ν := by
      have hlist : ∀ (ls : List ((Λ × ℤ) × (J →₀ ℕ))) (i : Fin ls.length),
          ls.get i + (ls.eraseIdx i.1).sum = ls.sum := by
        intro ls
        induction ls with
        | nil => intro i; exact Fin.elim0 i
        | cons x rest ih =>
          intro i
          refine Fin.cases ?_ (fun i' => ?_) i
          · simp
          · simp only [List.get_eq_getElem, List.getElem_cons_succ, Fin.val_succ,
              List.eraseIdx_cons_succ, List.sum_cons]
            rw [← ih i', List.get_eq_getElem]
            abel
      have h2 := congrArg Prod.snd (hlist Λ₁ a)
      simp only [Prod.snd_add] at h2
      rw [← hm_tot, ← h2]
      abel
    exact hSm_mem _ _ hsum_split
  have hclassB_ge : ∀ a : Fin Λ₁.length, B_min ≤ (Λ₁.get a).1.2 := by
    intro a
    by_contra hlt
    push Not at hlt
    have hlt_bU : (Λ₁.get a).1.2 < bU (ℓ a) (βs.get (Fin.cast hβs_len.symm a)) (Λ₁.get a).2 :=
      lt_of_lt_of_le hlt (hB_le_U (ℓ a) _ (hSM_mem _ (hwt_each a)) _ (hSm_each a))
    have h0 := hbU (ℓ a) (βs.get (Fin.cast hβs_len.symm a)) (Λ₁.get a).2 (Λ₁.get a).1.2 hlt_bU
    rw [hβs_get a] at h0
    exact hZ_at a h0
  -- Also `ψ.1.2 ≥ B_min` and `φ.1.2 ≥ B_min`
  have hψ_ge : B_min ≤ ψ.1.2 := by
    by_contra hlt; push Not at hlt
    have hψm : ψ.2 ∈ S_m := hSm_mem ψ.2 (φ.2 + Λ₁.sum.2) (by rw [← add_assoc, hm_tot])
    have h0 := hbY βψ ψ.2 ψ.1.2 (lt_of_lt_of_le hlt (hB_le_Y βψ (hSM_mem _ hwt_ψ) ψ.2 hψm)) n
    rw [hβψ] at h0
    exact hYne h0
  have hφ_ge : B_min ≤ φ.1.2 := by
    by_contra hlt; push Not at hlt
    have hφm : φ.2 ∈ S_m := hSm_mem φ.2 (ψ.2 + Λ₁.sum.2) (by rw [← hm_tot]; abel)
    have h0 := hbX βφ φ.2 φ.1.2 (lt_of_lt_of_le hlt (hB_le_X βφ (hSM_mem _ hwt_φ) φ.2 hφm))
    rw [hβφ] at h0
    exact hXne h0
  -- Sum the lower bounds over `Λ₁`
  have hΛ_k_ge : (idx_B.card : ℤ) * B_min ≤ Λ₁.sum.1.2 := by
    have hsum_eq : Λ₁.sum.1.2 = ∑ a : Fin Λ₁.length, (Λ₁.get a).1.2 := by
      have hgen : ∀ ls : List ((Λ × ℤ) × (J →₀ ℕ)), ls.sum.1.2 = (ls.map fun x => x.1.2).sum := by
        intro ls
        induction ls with
        | nil => simp
        | cons x rest ih => rw [List.sum_cons, List.map_cons, List.sum_cons, ← ih]; rfl
      rw [hgen, ← List.sum_ofFn]
      congr 1
      apply List.ext_getElem (by simp)
      intro i hi1 hi2; simp [List.getElem_ofFn]
    rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ idx_B)]
    have hpart1 : (idx_B.card : ℤ) * B_min ≤
        ∑ a ∈ Finset.univ.filter (· ∈ idx_B), (Λ₁.get a).1.2 := by
      have hfilt : Finset.univ.filter (· ∈ idx_B) = idx_B := by ext a; simp
      rw [hfilt]
      calc (idx_B.card : ℤ) * B_min = ∑ _a ∈ idx_B, B_min := by simp
        _ ≤ ∑ a ∈ idx_B, (Λ₁.get a).1.2 := Finset.sum_le_sum fun a _ => hclassB_ge a
    have hpart2 : 0 ≤ ∑ a ∈ Finset.univ.filter (· ∉ idx_B), (Λ₁.get a).1.2 :=
      Finset.sum_nonneg fun a ha => hclassA_pos a (Finset.mem_filter.mp ha).2
    linarith
  have hkd_le : kd ≤ K_max := by
    have hmul_le : ((R_max + Fintype.card ι : ℕ) : ℤ) * B_min ≤ (idx_B.card : ℤ) * B_min :=
      mul_le_mul_of_nonpos_right (by exact_mod_cast hcard_B) hB_le_0
    dsimp only [K_max]
    push_cast at hmul_le ⊢
    linarith
  exact ⟨hwt_d, hdiv_le, hkd_le⟩

/-- Single-monomial evaluation identity: the coefficient at `(val β, k, E ν)` of
`((-1)^a * (xi * yjs)) * (cYd * superMonomial u_split P₁)` equals the signed
finitely supported sum over block decompositions `(ψ, φ', Λ₁)`. -/
theorem single_monomial_eval_general
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜]
      (_ : ∀ (p q : ZMod 2) (x y : A), x ∈ 𝒜 p → y ∈ 𝒜 q → x * y = (-1 : A) ^ (p.val * q.val) * (y * x))
      {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
      (val : M → Λ) (_ : Function.Injective val) (_ : ∀ x y : M, val (x + y) = val x + val y)
      (enum : J ≃ {a : ℕ // 0 < a})
      (E : BulkIndex[db] → J →₀ ℕ)
      (_ : ∀ ν, E ν = ν.1.sum (fun a k => Finsupp.single (enum.symm a.val) k) +
        ∑ a ∈ ν.2, Finsupp.single (enum.symm a.val) 1)
      (sgn : BulkIndex[db] → ℤ)
      (_ : ∀ ν, sgn ν = bulkKoszulSign (fun j => 2 - (db (enum j) : ℤ))
        ((ν.2.sort (· ≤ ·)).map fun a => enum.symm a.val).get)
      (coeff : ℕ → A → Λ × ℤ → (J →₀ ℕ) → ℂ)
      (_ : ∀ (n' : ℕ) (w : A) (β' : M) (k' : ℤ) (ν' : BulkIndex[db]),
        coeff n' w (val β', k') (E ν') =
          (sgn ν' : ℂ) * laur.presentation.coefficient n' k' (coneBulkCoefficient data β' ν' (e w)))
      (_ : ∀ (n' : ℕ) (w : A) (l' : Λ × ℤ) (m' : J →₀ ℕ), l'.1 ∉ Set.range val → coeff n' w l' m' = 0)
      (_ : ∀ (n' : ℕ) (c : ℂ) (w : A) (l' : Λ × ℤ) (m' : J →₀ ℕ),
        coeff n' (c • w) l' m' = c * coeff n' w l' m')
      (_ : ∀ (w : A) (β' : M) (m' : J →₀ ℕ), ∃ b : ℤ, ∀ k' < b, ∀ n' : ℕ,
        coeff n' w (val β', k') m' = 0)
      (_ : ∀ {p : ZMod 2} {w : A}, w ∈ 𝒜 p → ∀ n' l' m', coeff n' w l' m' ≠ 0 →
        ((bulkOddExp (fun j => 2 - (db (enum j) : ℤ)) m' : ℕ) : ZMod 2) = p)
      {L : ℕ} (deg : Fin (L + 1) → ℕ) (t : ℤ)
      (i : Fin (L + 1)) (s : ZMod 2)
      (xi yjs cYd : A) (u_split : Fin (L + 1) → A)
      (τ_coord : Fin (L + 1) → Λ × ℤ → (J →₀ ℕ) → ℂ)
      (_ : xi ∈ 𝒜 ((t : ZMod 2) + (deg i : ZMod 2)))
      (_ : yjs ∈ 𝒜 s)
      (_ : cYd ∈ 𝒜 0)
      (_ : ∀ r, u_split r ∈ 𝒜 ((deg r : ℤ) : ZMod 2))
      (_ : ∀ z' : ℕ, 0 < z' → ∀ k' β' ν',
        laur.presentation.coefficient z' k' (coneBulkCoefficient data β' ν' (e cYd)) = 0)
      (_ : ∀ z' : ℕ, 0 < z' → ∀ k' β' ν',
        laur.presentation.coefficient z' k' (coneBulkCoefficient data β' ν' (e xi)) = 0)
      (_ : ∀ r (z' : ℕ), 0 < z' → ∀ k' β' ν',
        laur.presentation.coefficient z' k' (coneBulkCoefficient data β' ν' (e (u_split r))) = 0)
      (_ : ∀ r, r ≠ 0 → ∀ l' m', coeff 0 (u_split r) l' m' = τ_coord r l' m')
      (βd : M) (kd : ℤ)
      (_ : ∀ n' l' m', coeff n' cYd l' m' = if n' = 0 ∧ l' = (val βd, kd) ∧ m' = 0 then 1 else 0)
      (P₁ : Fin (L + 1) →₀ ℕ) (_ : P₁ 0 = 0)
      (β : M) (k : ℤ) (ν : BulkIndex[db]) (n : ℕ),
      (Function.support fun q : ((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ)) =>
        if ((val βd, kd), (0 : J →₀ ℕ)) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), E ν) ∧
            (P₁.toMultiset.sort (· ≤ ·)).length = q.2.2.length then
          bulkStarFamilySign (fun j => 2 - (db (enum j) : ℤ)) t deg q.1 q.2.1 q.2.2 P₁ *
            ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => τ_coord p.2 p.1.1 p.1.2).prod *
            coeff 0 xi q.2.1.1 q.2.1.2 *
            coeff n yjs q.1.1 q.1.2
        else 0).Finite ∧
      coeff n ((((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val)) * (xi * yjs)) *
          (cYd * superMonomial u_split P₁)) (val β, k) (E ν) =
        ∑ᶠ q : ((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ)),
          if ((val βd, kd), (0 : J →₀ ℕ)) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), E ν) ∧
              (P₁.toMultiset.sort (· ≤ ·)).length = q.2.2.length then
            bulkStarFamilySign (fun j => 2 - (db (enum j) : ℤ)) t deg q.1 q.2.1 q.2.2 P₁ *
              ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => τ_coord p.2 p.1.1 p.1.2).prod *
              coeff 0 xi q.2.1.1 q.2.1.2 *
              coeff n yjs q.1.1 q.1.2
          else 0 := by
  let := laur.commRing
  let := laur.algebra
  intro e 𝒜 _ hsuper Λ J _ _ val hval hvadd enum E hE sgn hsgn coeff
    hcoeff_at hcoeff_out hcoeff_smul hcoeff_Mbd hcoeff_par L deg t i s xi yjs cYd u_split τ_coord
    hxi_par hyjs_par hcYd_par hu_split_par hcYd_zfree hxi_zfree hu_split_zfree hu_split_coeff0
    βd kd hexp P₁ hP0 β k ν n
  let θ : J → ℤ := fun j => 2 - (db (enum j) : ℤ)
  have hθ_apply : ∀ a : {k : ℕ // 0 < k}, θ (enum.symm a) = 2 - (db a : ℤ) := fun a => by simp [θ]
  have hθodd : ∀ j : J, Odd (θ j) ↔ Odd (db (enum j)) := fun j => by
    dsimp only [θ]; rw [Int.odd_sub]
    have h2 : ¬ Odd (2 : ℤ) := by decide
    simp [h2, Int.even_natCast]
  have hval0 : val 0 = 0 := by
    have h0 := hvadd 0 0; rw [add_zero] at h0
    exact add_left_cancel (a := val 0) (by simpa using h0.symm)
  have hE0 : E (0, ∅) = 0 := by rw [hE]; simp
  have hsgn0 : sgn (0, ∅) = 1 := by rw [hsgn, bulkKoszulSign.eq_def]; simp
  have hEinj : Function.Injective E := fun ν₁ ν₂ h => by
    rw [hE, hE] at h; exact enumerationExponent_injective db enum.symm h
  have hS := laurentCoefficient_mul du laur
  have hsup := laurentCoefficient_support du hdu laur
  have hbd : ∀ w : laur.carrier, ∃ b : ℤ, ∀ a < b, ∀ z : ℕ,
      laur.presentation.coefficient z a w = 0 := fun w => (hsup w).1
  have hfinz : ∀ w k', {z : ℕ | laur.presentation.coefficient z k' w ≠ 0}.Finite :=
    fun w k' => (hsup w).2 k'
  let oddDeg : Fin (L + 1) → ℤ := fun r => if decide (deg r % 2 = 1) then 1 else 0
  have hoddDeg_iff : ∀ r : Fin (L + 1), Odd (oddDeg r) ↔ deg r % 2 = 1 := fun r => by
    dsimp only [oddDeg]; by_cases hmod : deg r % 2 = 1 <;> simp [hmod]
  have hsuperMon_par : ∀ P : Fin (L + 1) →₀ ℕ,
      superMonomial u_split P ∈ 𝒜 ((bulkOddExp oddDeg P : ℕ) : ZMod 2) := by
    intro P
    induction P using superMonomial_induction with
    | h0 =>
      rw [superMonomial_zero, bulkOddExp_def, Finsupp.sum_zero_index, Nat.cast_zero]
      exact SetLike.GradedOne.one_mem
    | h1 P' r hr ih =>
      rw [superMonomial_add_single_of_le u_split P' r hr]
      have hodd_add : ((bulkOddExp oddDeg (P' + Finsupp.single r 1) : ℕ) : ZMod 2) =
          ((deg r : ℤ) : ZMod 2) + ((bulkOddExp oddDeg P' : ℕ) : ZMod 2) := by
        rw [bulkOddExp_def, bulkOddExp_def,
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> ring),
          Finsupp.sum_single_index (by simp)]
        push_cast
        have hr_eq : (if Odd (oddDeg r) then (1 : ZMod 2) else 0) = ((deg r : ℕ) : ZMod 2) := by
          by_cases hmod : deg r % 2 = 1
          · have hodd : Odd (oddDeg r) := (hoddDeg_iff r).mpr hmod
            rw [ite_eq_left hodd, ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr hmod)]
          · have hne : ¬ Odd (oddDeg r) := fun h => hmod ((hoddDeg_iff r).mp h)
            rw [ite_eq_right hne, ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr (by omega))]
        rw [hr_eq, add_comm]
      rw [hodd_add]
      exact SetLike.GradedMul.mul_mem (hu_split_par r) ih
  let O : ZMod 2 := ((bulkOddExp oddDeg P₁ : ℕ) : ZMod 2)
  let a_exp : ℕ := (((deg i : ℤ) : ZMod 2).val * s.val) + (s.val * O.val)
  have hprod_reord : (((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val)) * (xi * yjs)) *
      (cYd * superMonomial u_split P₁) =
      ((-1 : ℂ) ^ a_exp) • ((cYd * (xi * superMonomial u_split P₁)) * yjs) := by
    have hcM_par : cYd * superMonomial u_split P₁ ∈ 𝒜 O := by
      have h := SetLike.GradedMul.mul_mem hcYd_par (hsuperMon_par P₁)
      rwa [zero_add] at h
    have hcomm1 : yjs * (cYd * superMonomial u_split P₁) =
        (-1 : A) ^ (s.val * O.val) * ((cYd * superMonomial u_split P₁) * yjs) :=
      hsuper s O _ _ hyjs_par hcM_par
    have hcomm2 : xi * cYd = cYd * xi := by
      have h := hsuper ((t : ZMod 2) + (deg i : ZMod 2)) 0 _ _ hxi_par hcYd_par
      simpa [ZMod.val_zero] using h
    have hneg_cent : ∀ (m' : ℕ) (w : A), (-1 : A) ^ m' * w = ((-1 : ℂ) ^ m') • w := fun m' w => by
      rw [Algebra.smul_def, map_pow, map_neg, map_one]
    have hneg_comm : ∀ (m' : ℕ) (w : A), w * (-1 : A) ^ m' = (-1 : A) ^ m' * w := fun m' w => by
      have h : (-1 : A) ^ m' = algebraMap ℂ A ((-1 : ℂ) ^ m') := by rw [map_pow, map_neg, map_one]
      rw [h, Algebra.commutes]
    calc (((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val)) * (xi * yjs)) *
          (cYd * superMonomial u_split P₁)
        = (-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val) *
            (xi * (yjs * (cYd * superMonomial u_split P₁))) := by simp only [mul_assoc]
      _ = (-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val) *
            (xi * ((-1 : A) ^ (s.val * O.val) * ((cYd * superMonomial u_split P₁) * yjs))) := by
              rw [hcomm1]
      _ = ((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val) * (-1 : A) ^ (s.val * O.val)) *
            ((xi * cYd) * superMonomial u_split P₁ * yjs) := by
              rw [← mul_assoc xi ((-1 : A) ^ (s.val * O.val)), hneg_comm (s.val * O.val) xi]
              simp only [mul_assoc]
      _ = (-1 : A) ^ a_exp * ((cYd * (xi * superMonomial u_split P₁)) * yjs) := by
              rw [← pow_add, hcomm2]; simp only [a_exp, mul_assoc]
      _ = ((-1 : ℂ) ^ a_exp) • ((cYd * (xi * superMonomial u_split P₁)) * yjs) :=
              hneg_cent a_exp _
  let cf : ℕ → ℤ → M → BulkIndex[db] → coneBulkCompletedAlgebra data → ℂ :=
    fun z' k' β' ν' w => laur.presentation.coefficient z' k' (coneBulkCoefficient data β' ν' w)
  let Fd : (Λ × ℤ) × (J →₀ ℕ) → ℂ := fun p => if p = ((val βd, kd), 0) then 1 else 0
  let Xi : (Λ × ℤ) × (J →₀ ℕ) → ℂ := fun p => coeff 0 xi p.1 p.2
  let Us : List ((Λ × ℤ) × (J →₀ ℕ) → ℂ) :=
    (P₁.toMultiset.sort (· ≤ ·)).map fun r p => coeff 0 (u_split r) p.1 p.2
  let Yjs : ℕ → (Λ × ℤ) × (J →₀ ℕ) → ℂ := fun z' p => coeff z' yjs p.1 p.2
  let xs : List (coneBulkCompletedAlgebra data) :=
    e cYd :: e xi :: (P₁.toMultiset.sort (· ≤ ·)).map (fun r => e (u_split r))
  have hxs_prod : xs.prod = e (cYd * (xi * superMonomial u_split P₁)) := by
    simp only [xs, List.prod_cons, map_mul, superMonomial_def]
    congr 2
    rw [map_list_prod, List.map_map]
    rfl
  have hone_z : ∀ z' : ℕ, 0 < z' → ∀ (k' : ℤ) (β' : M) (ν' : BulkIndex[db]),
      cf z' k' β' ν' (1 : coneBulkCompletedAlgebra data) = 0 := by
    intro z' hz' k' β' ν'
    dsimp only [cf]
    rw [coneBulkCoefficient_one_eq_ite]
    split_ifs
    · rw [laurentCoefficient_one, ite_eq_right (fun h0 => Nat.ne_of_gt hz' h0.1)]
    · rw [map_zero]
  have hone_0 : ∀ (β' : M) (ν' : BulkIndex[db]) (k' : ℤ),
      (if ((val β', k'), E ν') = 0 then (1 : ℂ) else 0) =
        (sgn ν' : ℂ) * cf 0 k' β' ν' (1 : coneBulkCompletedAlgebra data) := by
    intro β' ν' k'
    dsimp only [cf]
    rw [coneBulkCoefficient_one_eq_ite]
    by_cases h0 : β' = 0 ∧ ν' = (0, ∅)
    · rw [ite_eq_left h0, laurentCoefficient_one, h0.1, h0.2, hval0, hE0, hsgn0,
        Int.cast_one, one_mul]
      by_cases hk0 : k' = 0
      · subst hk0; simp
      · simp [hk0]
    · rw [ite_eq_right h0, map_zero, mul_zero]
      refine ite_eq_right fun heq => h0 ⟨?_, ?_⟩
      · exact hval (by rw [hval0]; exact congrArg (fun p : (Λ × ℤ) × (J →₀ ℕ) => p.1.1) heq)
      · exact hEinj ((congrArg Prod.snd heq).trans hE0.symm)
  have hF2 : List.Forall₂ (fun w G =>
      (∀ z' : ℕ, 0 < z' → ∀ (k' : ℤ) (β' : M) (ν' : BulkIndex[db]), cf z' k' β' ν' w = 0) ∧
      (∀ (β' : M) (ν' : BulkIndex[db]) (k' : ℤ), G ((val β', k'), E ν') = (sgn ν' : ℂ) * cf 0 k' β' ν' w) ∧
      (∀ (l' : Λ) (k' : ℤ) (m' : J →₀ ℕ), l' ∉ Set.range val → G ((l', k'), m') = 0))
      xs (Fd :: Xi :: Us) := by
    refine List.Forall₂.cons ⟨hcYd_zfree, ?_, ?_⟩ (List.Forall₂.cons ⟨hxi_zfree, ?_, ?_⟩ ?_)
    · intro β' ν' k'
      have h1 := hexp 0 (val β', k') (E ν')
      rw [hcoeff_at 0 _ β' k' ν'] at h1
      dsimp only [Fd, cf]
      rw [h1]
      by_cases h : ((val β', k'), E ν') = ((val βd, kd), 0)
      · rw [ite_eq_left h, ite_eq_left ⟨rfl, congrArg Prod.fst h, congrArg Prod.snd h⟩]
      · rw [ite_eq_right h, ite_eq_right (fun hc => h (Prod.ext hc.2.1 hc.2.2))]
    · intro l' k' m' hl
      dsimp only [Fd]
      exact ite_eq_right fun h => hl ⟨βd, (congrArg (fun q : (Λ × ℤ) × (J →₀ ℕ) => q.1.1) h).symm⟩
    · intro β' ν' k'; exact hcoeff_at 0 xi β' k' ν'
    · intro l' k' m' hl; exact hcoeff_out 0 xi (l', k') m' hl
    · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
      refine List.forall₂_same.mpr fun r _ => ⟨hu_split_zfree r, ?_, ?_⟩
      · intro β' ν' k'; exact hcoeff_at 0 (u_split r) β' k' ν'
      · intro l' k' m' hl; exact hcoeff_out 0 (u_split r) (l', k') m' hl
  have hprod_spec := coefficients_prod data laur.presentation.coefficient hS hbd hfinz cf rfl
    val hval hvadd enum.symm θ hθ_apply E hE sgn hsgn hone_z hone_0 xs (Fd :: Xi :: Us) hF2
  have hmul_spec := coefficients_mul_z data laur.presentation.coefficient hS hbd hfinz cf rfl
    val hval hvadd enum.symm θ hθ_apply E hE sgn hsgn
    (x := xs.prod) (y := e yjs) (F := bulkFamilyProdList θ (Fd :: Xi :: Us)) (G := Yjs)
    hprod_spec.1 hprod_spec.2.1 hprod_spec.2.2
    (fun z' β' ν' k' => hcoeff_at z' yjs β' k' ν')
    (fun z' l' k' m' hl => hcoeff_out z' yjs (l', k') m' hl)
  have hexpand := bulkFamilyProd_left_prodList_expand val hval hvadd θ βd kd Xi (Yjs n) Us
    (fun l' k' m' hl => hcoeff_out 0 xi (l', k') m' hl)
    (fun β' m' => by obtain ⟨b, hb⟩ := hcoeff_Mbd xi β' m'; exact ⟨b, fun k' hk' => hb k' hk' 0⟩)
    (fun l' k' m' hl => hcoeff_out n yjs (l', k') m' hl)
    (fun β' m' => by obtain ⟨b, hb⟩ := hcoeff_Mbd yjs β' m'; exact ⟨b, fun k' hk' => hb k' hk' n⟩)
    (fun U hU l' k' m' hl => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hU; exact hcoeff_out 0 (u_split r) (l', k') m' hl)
    (fun U hU β' m' => by
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hU
      obtain ⟨b, hb⟩ := hcoeff_Mbd (u_split r) β' m'; exact ⟨b, fun k' hk' => hb k' hk' 0⟩)
    β k (E ν)
  have hterm_eq : ∀ q : ((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ)),
      ((-1 : ℂ) ^ a_exp) *
        (if ((val βd, kd), 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), E ν) ∧
            q.2.2.length = Us.length then
          (bulkProdSign θ (((val βd, kd), 0) + q.2.1 + q.2.2.sum) q.1 : ℂ) *
            ((bulkKoszulSign θ (((q.2.1 :: q.2.2).flatMap fun w => w.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
            Xi q.2.1 * ((q.2.2.zip Us).map fun p => p.2 p.1).prod * Yjs n q.1
        else 0) =
      if ((val βd, kd), (0 : J →₀ ℕ)) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), E ν) ∧
          (P₁.toMultiset.sort (· ≤ ·)).length = q.2.2.length then
        bulkStarFamilySign θ t deg q.1 q.2.1 q.2.2 P₁ *
          ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => τ_coord p.2 p.1.1 p.1.2).prod *
          coeff 0 xi q.2.1.1 q.2.1.2 *
          coeff n yjs q.1.1 q.1.2
      else 0 := by
    intro q
    have hUs_len : Us.length = (P₁.toMultiset.sort (· ≤ ·)).length := List.length_map _
    by_cases hc : ((val βd, kd), (0 : J →₀ ℕ)) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), E ν) ∧
        (P₁.toMultiset.sort (· ≤ ·)).length = q.2.2.length
    · have hc' : ((val βd, kd), 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), E ν) ∧
          q.2.2.length = Us.length := ⟨hc.1, hc.2.symm.trans hUs_len.symm⟩
      rw [ite_eq_left hc', ite_eq_left hc]
      have hzip_eq : ((q.2.2.zip Us).map fun p => p.2 p.1).prod =
          ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => τ_coord p.2 p.1.1 p.1.2).prod := by
        congr 1
        apply List.ext_getElem (by simp [Us, hc.2])
        intro a' ha1 ha2
        simp only [List.getElem_map, List.getElem_zip, Us]
        have hr_ne0 : (P₁.toMultiset.sort (· ≤ ·))[a']'(by simp [Us, hc.2] at ha1; omega) ≠ 0 := by
          intro h0
          have hmem : (0 : Fin (L + 1)) ∈ P₁.toMultiset.sort (· ≤ ·) := h0 ▸ List.getElem_mem _
          rw [Multiset.mem_sort, Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hmem
          exact hmem hP0
        exact hu_split_coeff0 _ hr_ne0 _ _
      rw [hzip_eq]
      by_cases hXne : coeff 0 xi q.2.1.1 q.2.1.2 = 0
      · dsimp only [Xi]; rw [hXne]; ring
      by_cases hYne : coeff n yjs q.1.1 q.1.2 = 0
      · dsimp only [Yjs]; rw [hYne]; ring
      by_cases hUne : ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map
          fun p => τ_coord p.2 p.1.1 p.1.2).prod = 0
      · rw [hUne]; ring
      have hφ_par : ((bulkOddExp θ q.2.1.2 : ℕ) : ZMod 2) = (t : ZMod 2) + (deg i : ZMod 2) :=
        hcoeff_par hxi_par 0 q.2.1.1 q.2.1.2 hXne
      have hψ_par : ((bulkOddExp θ q.1.2 : ℕ) : ZMod 2) = s :=
        hcoeff_par hyjs_par n q.1.1 q.1.2 hYne
      have hΛ_par : ((bulkOddExp θ q.2.2.sum.2 : ℕ) : ZMod 2) = O := by
        have hgen : ∀ (bs : List ((Λ × ℤ) × (J →₀ ℕ))) (rs : List (Fin (L + 1))),
            bs.length = rs.length →
            (∀ p ∈ bs.zip rs, coeff 0 (u_split p.2) p.1.1 p.1.2 ≠ 0) →
            ((bulkOddExp θ bs.sum.2 : ℕ) : ZMod 2) =
              (rs.map fun r => ((deg r : ℤ) : ZMod 2)).sum := by
          intro bs
          induction bs with
          | nil =>
            intro rs hlr _
            cases rs with
            | nil => simp [bulkOddExp_def]
            | cons _ _ => simp at hlr
          | cons b rest ih =>
            intro rs hlr hne
            cases rs with
            | nil => simp at hlr
            | cons r rs' =>
              rw [List.sum_cons, Prod.snd_add, bulkOddExp_def,
                Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> ring),
                ← bulkOddExp_def, ← bulkOddExp_def, Nat.cast_add, List.map_cons, List.sum_cons]
              congr 1
              · exact hcoeff_par (hu_split_par r) 0 b.1 b.2 (hne (b, r) (List.mem_cons_self ..))
              · exact ih rs' (Nat.succ.inj hlr) (fun p hp => hne p (List.mem_cons_of_mem _ hp))
        have hne_zip : ∀ p ∈ q.2.2.zip (P₁.toMultiset.sort (· ≤ ·)),
            coeff 0 (u_split p.2) p.1.1 p.1.2 ≠ 0 := by
          intro p hp h0
          apply hUne
          refine List.prod_eq_zero (List.mem_map.mpr ⟨p, hp, ?_⟩)
          have hr_ne0 : p.2 ≠ 0 := by
            have hmem : p.2 ∈ P₁.toMultiset.sort (· ≤ ·) := (List.of_mem_zip hp).2
            rw [Multiset.mem_sort, Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hmem
            intro h'; rw [h'] at hmem; exact hmem hP0
          rw [← hu_split_coeff0 p.2 hr_ne0 p.1.1 p.1.2, h0]
        rw [hgen q.2.2 (P₁.toMultiset.sort (· ≤ ·)) hc.2.symm hne_zip]
        have hO_eq : ((P₁.toMultiset.sort (· ≤ ·)).map fun r => ((deg r : ℤ) : ZMod 2)).sum = O := by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq]
          dsimp only [O]
          rw [bulkOddExp_def, Finsupp.sum, Nat.cast_sum]
          change (Multiset.map (fun r => ((deg r : ℤ) : ZMod 2))
            (∑ r ∈ P₁.support, P₁ r • ({r} : Multiset (Fin (L + 1))))).sum = _
          have hms : ∀ (S : Finset (Fin (L + 1))) (f : Fin (L + 1) → Multiset (Fin (L + 1))),
              (Multiset.map (fun r => ((deg r : ℤ) : ZMod 2)) (∑ r ∈ S, f r)).sum =
                ∑ r ∈ S, (Multiset.map (fun r => ((deg r : ℤ) : ZMod 2)) (f r)).sum := by
            intro S f
            induction S using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Multiset.map_add, Multiset.sum_add, ih]
          rw [hms]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Multiset.map_nsmul, Multiset.map_singleton, Multiset.sum_nsmul,
            Multiset.sum_singleton, nsmul_eq_mul]
          by_cases hmod : deg r % 2 = 1
          · have hodd : Odd (oddDeg r) := (hoddDeg_iff r).mpr hmod
            rw [ite_eq_left hodd, Int.cast_natCast,
              ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr hmod), mul_one]
          · have hne : ¬ Odd (oddDeg r) := fun h => hmod ((hoddDeg_iff r).mp h)
            rw [ite_eq_right hne, Nat.cast_zero, Int.cast_natCast,
              ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr (Nat.mod_two_ne_one.mp hmod)), mul_zero]
        exact hO_eq
      have hsq : ∀ j', Odd (θ j') → (q.2.1.2 + q.2.2.sum.2 + q.1.2) j' ≤ 1 := by
        intro j' hj'
        have htot_m : q.2.1.2 + q.2.2.sum.2 + q.1.2 = E ν := by
          have h1 := congrArg Prod.snd hc.1
          simp only [Prod.snd_add, zero_add] at h1
          rw [← h1]; abel
        rw [htot_m, hE]
        have hraw := (mem_range_enumerationExponent_iff db enum.symm
          (ν.1.sum (fun a k => Finsupp.single (enum.symm a.val) k) +
            ∑ a ∈ ν.2, Finsupp.single (enum.symm a.val) 1)).mp ⟨ν, rfl⟩
          (enum j') ((hθodd j').mp hj')
        simpa using hraw
      have ha_eq : (a_exp : ZMod 2) = (deg i : ZMod 2) * s + s * O := by
        dsimp only [a_exp]; push_cast; simp
      have hsign := bulkProd_sign_eq_bulkStarFamilySign θ t deg i s (val βd, kd)
        q.1 q.2.1 q.2.2 P₁ a_exp ha_eq hsq hφ_par hψ_par hΛ_par
      dsimp only [Xi, Yjs]
      calc ((-1 : ℂ) ^ a_exp) *
            ((bulkProdSign θ (((val βd, kd), 0) + q.2.1 + q.2.2.sum) q.1 : ℂ) *
              ((bulkKoszulSign θ (((q.2.1 :: q.2.2).flatMap fun w => w.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
              coeff 0 xi q.2.1.1 q.2.1.2 *
              ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => τ_coord p.2 p.1.1 p.1.2).prod *
              coeff n yjs q.1.1 q.1.2)
          = (((-1 : ℂ) ^ a_exp) *
              (bulkProdSign θ (((val βd, kd), 0) + q.2.1 + q.2.2.sum) q.1 : ℂ) *
              ((bulkKoszulSign θ (((q.2.1 :: q.2.2).flatMap fun w => w.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ)) *
            ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => τ_coord p.2 p.1.1 p.1.2).prod *
            coeff 0 xi q.2.1.1 q.2.1.2 *
            coeff n yjs q.1.1 q.1.2 := by ring
        _ = bulkStarFamilySign θ t deg q.1 q.2.1 q.2.2 P₁ *
              ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => τ_coord p.2 p.1.1 p.1.2).prod *
              coeff 0 xi q.2.1.1 q.2.1.2 *
              coeff n yjs q.1.1 q.1.2 := by rw [hsign]
    · have hc' : ¬ (((val βd, kd), 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), E ν) ∧
          q.2.2.length = Us.length) := fun h => hc ⟨h.1, hUs_len.symm.trans h.2.symm⟩
      rw [ite_eq_right hc', ite_eq_right hc, mul_zero]
  have hfin_target : (Function.support fun q : ((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ)) =>
      if ((val βd, kd), (0 : J →₀ ℕ)) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), E ν) ∧
          (P₁.toMultiset.sort (· ≤ ·)).length = q.2.2.length then
        bulkStarFamilySign θ t deg q.1 q.2.1 q.2.2 P₁ *
          ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => τ_coord p.2 p.1.1 p.1.2).prod *
          coeff 0 xi q.2.1.1 q.2.1.2 *
          coeff n yjs q.1.1 q.1.2
      else 0).Finite := by
    refine hexpand.1.subset fun q hq => ?_
    rw [Function.mem_support] at hq ⊢
    rw [← hterm_eq q] at hq
    exact right_ne_zero_of_mul hq
  refine ⟨hfin_target, ?_⟩
  rw [hprod_reord, hcoeff_smul, hcoeff_at n _ β k ν, map_mul, ← hxs_prod]
  change ((-1 : ℂ) ^ a_exp) * ((sgn ν : ℂ) * cf n k β ν (xs.prod * e yjs)) = _
  rw [← hmul_spec.1 n β ν k, hexpand.2]
  rw [← smul_eq_mul]
  exact ((LinearMap.lsmul ℂ ℂ ((-1 : ℂ) ^ a_exp)).toAddMonoidHom.map_finsum hexpand.1).trans
    (finsum_congr fun q => hterm_eq q)

/-- Finite-sum assembly matching the expanded evaluated product sum over `d ∈ S_d, P₁ ∈ S_P1 d`
with the `n`-th polynomial coefficient of `bulkStarFamily`. -/
theorem star_rhs_finset_assembly
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
    (val : M → Λ) (hval : Function.Injective val) (hvadd : ∀ x y : M, val (x + y) = val x + val y)
    (θ : J → ℤ)
    (Y : SmoothProjectiveComplexVariety) {L : ℕ}
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexp_rng : ∀ d, (exponent d).1 ∈ Set.range val)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : Λ × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (t : ℤ)
    (fx : Fin (L + 1) → Λ × ℤ → (J →₀ ℕ) → ℂ)
    (fy : Fin (L + 1) → ℕ → Λ × ℤ → (J →₀ ℕ) → ℂ)
    (fy_part : Fin (L + 1) → ZMod 2 → ℕ → Λ × ℤ → (J →₀ ℕ) → ℂ)
    (hfy_sum : ∀ j n l' m', ∑ s : ZMod 2, fy_part j s n l' m' = fy j n l' m')
    (hfy_part_ne : ∀ j s n l' m', fy_part j s n l' m' ≠ 0 → fy j n l' m' ≠ 0)
    (hfx_out : ∀ i l' k' m', l' ∉ Set.range val → fx i (l', k') m' = 0)
    (hfx_bd : ∀ i β' m', ∃ b : ℤ, ∀ k' < b, fx i (val β', k') m' = 0)
    (hfy_out : ∀ j n' l' k' m', l' ∉ Set.range val → fy j n' (l', k') m' = 0)
    (hfy_bd : ∀ j β' m', ∃ b : ℤ, ∀ k' < b, ∀ n' : ℕ, fy j n' (val β', k') m' = 0)
    (hτ_out : ∀ r, r ≠ 0 → ∀ l' k' m', l' ∉ Set.range val →
      ((quantumPoincareBasis Y φ).1.map (DirectSum.congrLinearEquiv fun n =>
        (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv)).repr
        (τ (l', k') m') r = 0)
    (hτ_bd : ∀ r, r ≠ 0 → ∀ β' m', ∃ b : ℤ, ∀ k' < b,
      ((quantumPoincareBasis Y φ).1.map (DirectSum.congrLinearEquiv fun n =>
        (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv)).repr
        (τ (val β', k') m') r = 0)
    (v_poly : Λ × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hv_poly : ∀ l' m' n', (v_poly l' m').coeff n' =
      ∑ j : Fin (L + 1), fy j n' l' m' •
        ((quantumPoincareBasis Y φ).1.map (DirectSum.congrLinearEquiv fun n =>
          (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv)) j)
    (β : M) (k : ℤ) (m : J →₀ ℕ) (n : ℕ)
    (S_d : Finset (effectiveNumericalCurveClasses Y.structureMap))
    (S_P1 : effectiveNumericalCurveClasses Y.structureMap → Finset (Fin (L + 1) →₀ ℕ))
    (hSP1_zero : ∀ d, ∀ P₁ ∈ S_P1 d, P₁ 0 = 0)
    (hSP1_odd : ∀ d, ∀ P₁ ∈ S_P1 d, ∀ r, Odd (deg r) → P₁ r ≤ 1)
    (hsupp_dP : ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (i j k' : Fin (L + 1)) (n' : ℕ)
      (ψ φ' : (Λ × ℤ) × (J →₀ ℕ)) (P₁ : Fin (L + 1) →₀ ℕ) (Λ₁ : List ((Λ × ℤ) × (J →₀ ℕ))),
      P₁ 0 = 0 →
      (∀ r, Odd (deg r) → P₁ r ≤ 1) →
      (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
      (exponent d, (0 : J →₀ ℕ)) + ψ + φ' + Λ₁.sum = ((val β, k), m) →
      bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d P₁ ≠ 0 →
      fy j n' ψ.1 ψ.2 ≠ 0 →
      fx i φ'.1 φ'.2 ≠ 0 →
      ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p =>
        ((quantumPoincareBasis Y φ).1.map (DirectSum.congrLinearEquiv fun n =>
          (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv)).repr
          (τ p.1.1 p.1.2) p.2).prod ≠ 0 →
      d ∈ S_d ∧ P₁ ∈ S_P1 d)
    (singleCoeff : Fin (L + 1) → Fin (L + 1) → ZMod 2 →
      effectiveNumericalCurveClasses Y.structureMap → (Fin (L + 1) →₀ ℕ) → ℂ)
    (hsingle : ∀ i j s d P₁, P₁ 0 = 0 →
      singleCoeff i j s d P₁ =
        ∑ᶠ q : ((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ)),
          if (exponent d, (0 : J →₀ ℕ)) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧
              (P₁.toMultiset.sort (· ≤ ·)).length = q.2.2.length then
            bulkStarFamilySign θ t deg q.1 q.2.1 q.2.2 P₁ *
              ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p =>
                ((quantumPoincareBasis Y φ).1.map (DirectSum.congrLinearEquiv fun n =>
                  (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv)).repr
                  (τ p.1.1 p.1.2) p.2).prod *
              fx i q.2.1.1 q.2.1.2 *
              fy_part j s n q.1.1 q.1.2
          else 0) :
    let eCoh : Hℂ[Y] ≃ₗ[ℂ] OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
      DirectSum.congrLinearEquiv fun n =>
        (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
    let bas : Module.Basis (Fin (L + 1)) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :=
      (quantumPoincareBasis Y φ).1.map eCoh
    let fx_vec : Λ × ℤ → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
      fun l' m' => ∑ i : Fin (L + 1), fx i l' m' • bas i
    (∑ d ∈ S_d, ∑ P₁ ∈ (S_P1 d).attach, ∑ i : Fin (L + 1),
      ∑ j : Fin (L + 1), ∑ s : ZMod 2, ∑ k' : Fin (L + 1),
        ((character d * bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d P₁.1) *
          singleCoeff i j s d P₁.1) •
          eCoh ((quantumPoincareBasis Y φ).2.1 k')) =
      (bulkStarFamily Y θ exponent character bas deg B cor τ t fx_vec v_poly (val β, k) m).coeff n := by
  intro eCoh bas fx_vec
  have hfinsupp_sum_apply : ∀ {α ι' M' : Type} [AddCommMonoid M']
      (s : Finset α) (f : α → ι' →₀ M') (r : ι'), (∑ a ∈ s, f a) r = ∑ a ∈ s, f a r :=
    fun s f r => map_sum (Finsupp.applyAddHom r) f s
  have hrep_fx : ∀ l' m' i, bas.repr (fx_vec l' m') i = fx i l' m' := fun l' m' i => by
    dsimp only [fx_vec]
    rw [map_sum, hfinsupp_sum_apply]
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hrep_v : ∀ l' m' n' j, bas.repr ((v_poly l' m').coeff n') j = fy j n' l' m' := fun l' m' n' j => by
    rw [hv_poly]
    change bas.repr (∑ j' : Fin (L + 1), fy j' n' l' m' • bas j') j = fy j n' l' m'
    rw [map_sum, hfinsupp_sum_apply]
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let HY := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let starTerm : (effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (J →₀ ℕ)) ×
      ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ)) × (Fin (L + 1) →₀ ℕ) × Fin (L + 1) × ℕ) →
      Polynomial HY := fun s =>
    if (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = ((val β, k), m) ∧
        (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length then
      (character s.1 * bulkStarFamilySign θ t deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
        ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
          fun p => (bas.repr (τ p.1.1 p.1.2)) p.2).prod *
        (bas.repr (fx_vec s.2.2.1.1 s.2.2.1.2)) s.2.2.2.2.2.1) •
        Polynomial.monomial s.2.2.2.2.2.2
          (bulkProdOrd Y bas (fun k' => decide (deg k' % 2 = 1)) B cor
            (bas s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
            ((v_poly s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1)
    else 0
  have hq_fin_all : ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (P₁ : Fin (L + 1) →₀ ℕ)
      (i : Fin (L + 1)), P₁ 0 = 0 →
      ∃ S_q : Finset (((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ))),
        ∀ (n' : ℕ) (q : ((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ))),
          (exponent d, (0 : J →₀ ℕ)) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) →
          (P₁.toMultiset.sort (· ≤ ·)).length = q.2.2.length →
          ((v_poly q.1.1 q.1.2).coeff n') ≠ 0 →
          fx i q.2.1.1 q.2.1.2 ≠ 0 →
          ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => bas.repr (τ p.1.1 p.1.2) p.2).prod ≠ 0 →
          q ∈ S_q := by
    intro d P₁ i hP0
    obtain ⟨βd, hβd⟩ := hexp_rng d
    let Y_ind : (Λ × ℤ) × (J →₀ ℕ) → ℂ := fun p =>
      if ∃ (j : Fin (L + 1)) (n' : ℕ), fy j n' p.1 p.2 ≠ 0 then 1 else 0
    have hY_ind0 : ∀ (l' : Λ) (k' : ℤ) (m' : J →₀ ℕ), l' ∉ Set.range val → Y_ind ((l', k'), m') = 0 := by
      intro l' k' m' hl
      dsimp only [Y_ind]
      refine ite_eq_right ?_
      rintro ⟨j, n', hne⟩
      exact hne (hfy_out j n' l' k' m' hl)
    have hY_indbd : ∀ (β' : M) (m' : J →₀ ℕ), ∃ b : ℤ, ∀ k' < b, Y_ind ((val β', k'), m') = 0 := by
      intro β' m'
      choose bY hbY using fun j => hfy_bd j β' m'
      let b0 := (Finset.univ.image bY).min' (Finset.image_nonempty.mpr ⟨0, Finset.mem_univ _⟩)
      refine ⟨b0, fun k' hk' => ?_⟩
      dsimp only [Y_ind]
      refine ite_eq_right ?_
      rintro ⟨j, n', hne⟩
      have hle : b0 ≤ bY j := Finset.min'_le _ _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
      exact hne (hbY j k' (lt_of_lt_of_le hk' hle) n')
    let Us : List ((Λ × ℤ) × (J →₀ ℕ) → ℂ) :=
      (P₁.toMultiset.sort (· ≤ ·)).map fun r p => bas.repr (τ p.1 p.2) r
    have hmem_ne0 : ∀ r ∈ P₁.toMultiset.sort (· ≤ ·), r ≠ 0 := by
      intro r hr h0
      rw [h0, Multiset.mem_sort, Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hr
      exact hr hP0
    have hexp_ind := bulkFamilyProd_left_prodList_expand val hval hvadd θ βd (exponent d).2
      (fun p => fx i p.1 p.2) Y_ind Us
      (fun l' k' m' hl => hfx_out i l' k' m' hl)
      (fun β' m' => hfx_bd i β' m')
      hY_ind0 hY_indbd
      (fun U hU l' k' m' hl => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hU; exact hτ_out r (hmem_ne0 r hr) l' k' m' hl)
      (fun U hU β' m' => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hU; exact hτ_bd r (hmem_ne0 r hr) β' m')
      β k m
    refine ⟨hexp_ind.1.toFinset, fun n' q hsum hlen hvne hXne hτne => ?_⟩
    rw [Set.Finite.mem_toFinset, Function.mem_support]
    have hsum' : ((val βd, (exponent d).2), (0 : J →₀ ℕ)) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) := by
      have heq : exponent d = (val βd, (exponent d).2) := Prod.ext hβd.symm rfl
      rwa [heq] at hsum
    have hlen' : q.2.2.length = Us.length := hlen.symm.trans (List.length_map _).symm
    rw [ite_eq_left ⟨hsum', hlen'⟩]
    have hY1 : Y_ind q.1 = 1 := by
      dsimp only [Y_ind]
      refine ite_eq_left ?_
      rw [hv_poly] at hvne
      by_contra hnot
      push Not at hnot
      apply hvne
      exact Finset.sum_eq_zero fun j _ => by rw [hnot j n', zero_smul]
    have hUne : ((q.2.2.zip Us).map fun p => p.2 p.1).prod ≠ 0 := by
      have hlist_eq : ((q.2.2.zip Us).map fun p => p.2 p.1) =
          ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => bas.repr (τ p.1.1 p.1.2) p.2) := by
        apply List.ext_getElem (by simp [Us, hlen])
        intro a' ha1 ha2
        simp only [List.getElem_map, List.getElem_zip, Us]
      rw [hlist_eq]
      exact hτne
    have hs1 : (bulkProdSign θ (((val βd, (exponent d).2), 0) + q.2.1 + q.2.2.sum) q.1 : ℂ) ≠ 0 := by
      rw [bulkProdSign_eq]
      exact_mod_cast pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)
    have hs2 : ((bulkKoszulSign θ (((q.2.1 :: q.2.2).flatMap fun w => w.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) ≠ 0 := by
      rw [bulkKoszulSign_blocks_eq]
      exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    rw [hY1, mul_one]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs1 hs2) hXne) hUne
  choose Sq hSq using fun (d : effectiveNumericalCurveClasses Y.structureMap)
      (P₁ : {P₁ // P₁ ∈ S_P1 d}) (i : Fin (L + 1)) =>
    hq_fin_all d P₁.1 i (hSP1_zero d P₁.1 P₁.2)
  let S_star : Finset (effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (J →₀ ℕ)) ×
      ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ)) × (Fin (L + 1) →₀ ℕ) × Fin (L + 1) × ℕ) :=
    S_d.biUnion fun d => (S_P1 d).attach.biUnion fun P₁ => Finset.univ.biUnion fun i =>
      (Sq d P₁ i).biUnion fun q =>
        (v_poly q.1.1 q.1.2).support.image fun n' => (d, q.1, q.2.1, q.2.2, P₁.1, i, n')
  have hstar_supp : Function.support starTerm ⊆ S_star := by
    intro s hs
    rw [Function.mem_support] at hs
    dsimp only [starTerm] at hs
    by_cases hc : (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = ((val β, k), m) ∧
        (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length
    · rw [ite_eq_left hc] at hs
      have hsc_ne : character s.1 * bulkStarFamilySign θ t deg s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 *
          ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
            fun p => (bas.repr (τ p.1.1 p.1.2)) p.2).prod *
          (bas.repr (fx_vec s.2.2.1.1 s.2.2.1.2)) s.2.2.2.2.2.1 ≠ 0 := fun h0 => hs (by rw [h0, zero_smul])
      have hXne : fx s.2.2.2.2.2.1 s.2.2.1.1 s.2.2.1.2 ≠ 0 := by
        have h1 := right_ne_zero_of_mul hsc_ne
        rwa [hrep_fx] at h1
      have hτne : ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
          fun p => (bas.repr (τ p.1.1 p.1.2)) p.2).prod ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul hsc_ne)
      have hprod_ne : bulkProdOrd Y bas (fun k' => decide (deg k' % 2 = 1)) B cor
          (bas s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
          ((v_poly s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) s.1 s.2.2.2.2.1 ≠ 0 := by
        intro h0; apply hs; rw [h0, Polynomial.monomial_zero_right, smul_zero]
      have hvne : (v_poly s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2 ≠ 0 := by
        intro h0; apply hprod_ne
        rw [h0, bulkProdOrd_right_sum Y B cor hIn]; simp
      rw [bulkProdOrd_right_sum Y B cor hIn] at hprod_ne
      obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hprod_ne
      have hYne : fy j s.2.2.2.2.2.2 s.2.1.1 s.2.1.2 ≠ 0 := by
        have h1 : bas.repr ((v_poly s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2) j ≠ 0 :=
          fun h0 => hj_ne (by rw [h0, zero_smul])
        rwa [hrep_v] at h1
      have hP0 : s.2.2.2.2.1 0 = 0 := by
        by_contra h0
        have hpos : 0 < s.2.2.2.2.1 0 := Nat.pos_of_ne_zero h0
        rw [bulkProdOrd_eq_zero_of_unit Y φ deg hφ hunit B cor hIn _ j s.1 _ hpos, smul_zero] at hj_ne
        exact hj_ne rfl
      rw [bulkProdOrd_eq_sum_bulkCorrelatorCoefficient Y φ deg hφ hunit B cor hIn _ j s.1 _] at hj_ne
      rw [Finset.smul_sum] at hj_ne
      obtain ⟨k', _, hk'_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj_ne
      have hPodd : ∀ r, Odd (deg r) → s.2.2.2.2.1 r ≤ 1 := by
        by_contra hnot; rw [ite_eq_right hnot, zero_smul, smul_zero] at hk'_ne; exact hk'_ne rfl
      have hcor_ne : bulkCorrelatorCoefficient Y (⇑φ) deg hφ s.2.2.2.2.2.1 j k' s.1 s.2.2.2.2.1 ≠ 0 := by
        rw [ite_eq_left hPodd] at hk'_ne
        intro h0; rw [h0, zero_smul, smul_zero] at hk'_ne; exact hk'_ne rfl
      obtain ⟨hd_mem, hP1_mem⟩ := hsupp_dP s.1 s.2.2.2.2.2.1 j k' s.2.2.2.2.2.2
        s.2.1 s.2.2.1 s.2.2.2.2.1 s.2.2.2.1 hP0 hPodd hc.2 hc.1 hcor_ne hYne hXne hτne
      have hq_mem : (s.2.1, s.2.2.1, s.2.2.2.1) ∈ Sq s.1 ⟨s.2.2.2.2.1, hP1_mem⟩ s.2.2.2.2.2.1 :=
        hSq s.1 ⟨s.2.2.2.2.1, hP1_mem⟩ s.2.2.2.2.2.1 s.2.2.2.2.2.2
          (s.2.1, s.2.2.1, s.2.2.2.1) hc.1 hc.2 hvne hXne hτne
      rw [Finset.mem_coe]
      refine Finset.mem_biUnion.mpr ⟨s.1, hd_mem,
        Finset.mem_biUnion.mpr ⟨⟨s.2.2.2.2.1, hP1_mem⟩, Finset.mem_attach _ _,
          Finset.mem_biUnion.mpr ⟨s.2.2.2.2.2.1, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨(s.2.1, s.2.2.1, s.2.2.2.1), hq_mem,
              Finset.mem_image.mpr ⟨s.2.2.2.2.2.2, Polynomial.mem_support_iff.mpr hvne, rfl⟩⟩⟩⟩⟩
    · rw [ite_eq_right hc] at hs; exact absurd rfl hs
  have hRHS_fin : (bulkStarFamily Y θ exponent character bas deg B cor τ t fx_vec v_poly (val β, k) m).coeff n =
      ∑ d ∈ S_d, ∑ P₁ ∈ (S_P1 d).attach, ∑ i : Fin (L + 1), ∑ q ∈ Sq d P₁ i,
        if (exponent d, 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧
            (P₁.1.toMultiset.sort (· ≤ ·)).length = q.2.2.length then
          (character d * bulkStarFamilySign θ t deg q.1 q.2.1 q.2.2 P₁.1 *
            ((q.2.2.zip (P₁.1.toMultiset.sort (· ≤ ·))).map
              fun p => bas.repr (τ p.1.1 p.1.2) p.2).prod *
            fx i q.2.1.1 q.2.1.2) •
            bulkProdOrd Y bas (fun k' => decide (deg k' % 2 = 1)) B cor
              (bas i) (decide (deg i % 2 = 1))
              ((v_poly q.1.1 q.1.2).coeff n) d P₁.1
        else 0 := by
    have hpoly_sum_coeff : ∀ {α : Type} (S : Finset α) (f : α → Polynomial HY),
        (∑ a ∈ S, f a).coeff n = ∑ a ∈ S, (f a).coeff n := fun S f => by
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
    rw [bulkStarFamily_def]
    rw [show (∑ᶠ s, _) = ∑ᶠ s, starTerm s from finsum_congr fun s => by
      dsimp only [starTerm]; split_ifs <;> rfl]
    rw [finsum_eq_sum_of_support_subset starTerm hstar_supp, hpoly_sum_coeff]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun P₁ _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_image (fun n₁ _ n₂ _ h => by simpa using h)]
            have hcoeff_term : ∀ n' : ℕ,
                (starTerm (d, q.1, q.2.1, q.2.2, P₁.1, i, n')).coeff n =
                  if n' = n then
                    if (exponent d, 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧
                        (P₁.1.toMultiset.sort (· ≤ ·)).length = q.2.2.length then
                      (character d * bulkStarFamilySign θ t deg q.1 q.2.1 q.2.2 P₁.1 *
                        ((q.2.2.zip (P₁.1.toMultiset.sort (· ≤ ·))).map
                          fun p => bas.repr (τ p.1.1 p.1.2) p.2).prod *
                        fx i q.2.1.1 q.2.1.2) •
                        bulkProdOrd Y bas (fun k' => decide (deg k' % 2 = 1)) B cor
                          (bas i) (decide (deg i % 2 = 1))
                          ((v_poly q.1.1 q.1.2).coeff n) d P₁.1
                    else 0
                  else 0 := by
              intro n'
              dsimp only [starTerm]
              rw [hrep_fx]
              by_cases hc : (exponent d, 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧
                  (P₁.1.toMultiset.sort (· ≤ ·)).length = q.2.2.length
              · rw [ite_eq_left hc, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial]
                by_cases hn' : n' = n
                · subst hn'; simp [hc]
                · simp [hn']
              · rw [ite_eq_right hc, Polynomial.coeff_zero]
                split_ifs <;> rfl
            rw [Finset.sum_congr rfl fun n' _ => hcoeff_term n']
            by_cases hn_mem : n ∈ (v_poly q.1.1 q.1.2).support
            · rw [Finset.sum_eq_single n (fun n' _ hne => ite_eq_right hne) (fun h => absurd hn_mem h),
                ite_eq_left rfl]
            · rw [Finset.sum_eq_zero fun n' hn' => ite_eq_right (fun h => hn_mem (by rwa [← h]))]
              have hv0 : (v_poly q.1.1 q.1.2).coeff n = 0 := Polynomial.notMem_support_iff.mp hn_mem
              symm
              split_ifs
              · rw [hv0, bulkProdOrd_right_sum Y B cor hIn]; simp
              · rfl
          · intro q₁ _ q₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro s h1 h2
            rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
            exact hne (by
              have h1' : q₂.1 = q₁.1 := congrArg (fun z => z.2.1) heq
              have h2' : q₂.2.1 = q₁.2.1 := congrArg (fun z => z.2.2.1) heq
              have h3' : q₂.2.2 = q₁.2.2 := congrArg (fun z => z.2.2.2.1) heq
              exact Prod.ext h1'.symm (Prod.ext h2'.symm h3'.symm))
        · intro i₁ _ i₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro s h1 h2
          rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
          rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
          rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
          rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
          exact hne (congrArg (fun z => z.2.2.2.2.2.1) heq).symm
      · intro P₁ _ P₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro s h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1'⟩
        rcases Finset.mem_biUnion.mp h1' with ⟨_, _, h1''⟩
        rcases Finset.mem_image.mp h1'' with ⟨_, _, rfl⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2'⟩
        rcases Finset.mem_biUnion.mp h2' with ⟨_, _, h2''⟩
        rcases Finset.mem_image.mp h2'' with ⟨_, _, heq⟩
        exact hne (Subtype.ext (congrArg (fun z => z.2.2.2.2.1) heq).symm)
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨_, _, h1a⟩
      rcases Finset.mem_biUnion.mp h1a with ⟨_, _, h1b⟩
      rcases Finset.mem_biUnion.mp h1b with ⟨_, _, h1c⟩
      rcases Finset.mem_image.mp h1c with ⟨_, _, rfl⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨_, _, h2a⟩
      rcases Finset.mem_biUnion.mp h2a with ⟨_, _, h2b⟩
      rcases Finset.mem_biUnion.mp h2b with ⟨_, _, h2c⟩
      rcases Finset.mem_image.mp h2c with ⟨_, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  rw [hRHS_fin]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun P₁ _ =>
    Finset.sum_congr rfl fun i _ => ?_
  have hsingle_sum : ∀ j (s : ZMod 2),
      singleCoeff i j s d P₁.1 =
        ∑ q ∈ Sq d P₁ i,
          if (exponent d, (0 : J →₀ ℕ)) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧
              (P₁.1.toMultiset.sort (· ≤ ·)).length = q.2.2.length then
            bulkStarFamilySign θ t deg q.1 q.2.1 q.2.2 P₁.1 *
              ((q.2.2.zip (P₁.1.toMultiset.sort (· ≤ ·))).map fun p => bas.repr (τ p.1.1 p.1.2) p.2).prod *
              fx i q.2.1.1 q.2.1.2 *
              fy_part j s n q.1.1 q.1.2
          else 0 := by
    intro j s
    rw [hsingle i j s d P₁.1 (hSP1_zero d P₁.1 P₁.2)]
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    rw [Function.mem_support] at hq
    by_cases hc : (exponent d, (0 : J →₀ ℕ)) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧
        (P₁.1.toMultiset.sort (· ≤ ·)).length = q.2.2.length
    · rw [ite_eq_left hc] at hq
      have hYne : fy_part j s n q.1.1 q.1.2 ≠ 0 := right_ne_zero_of_mul hq
      have hYne' : fy j n q.1.1 q.1.2 ≠ 0 := hfy_part_ne j s n q.1.1 q.1.2 hYne
      have hvne : (v_poly q.1.1 q.1.2).coeff n ≠ 0 := by
        intro h0
        have h1 := congrArg (fun w => bas.repr w j) h0
        rw [hrep_v, map_zero, Finsupp.zero_apply] at h1
        exact hYne' h1
      have hXne : fx i q.2.1.1 q.2.1.2 ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul hq)
      have hτne : ((q.2.2.zip (P₁.1.toMultiset.sort (· ≤ ·))).map fun p => bas.repr (τ p.1.1 p.1.2) p.2).prod ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hq))
      exact Finset.mem_coe.mpr (hSq d P₁ i n q hc.1 hc.2 hvne hXne hτne)
    · rw [ite_eq_right hc] at hq; exact absurd rfl hq
  calc (∑ j : Fin (L + 1), ∑ s : ZMod 2, ∑ k' : Fin (L + 1),
        ((character d * bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d P₁.1) *
          singleCoeff i j s d P₁.1) •
          eCoh ((quantumPoincareBasis Y φ).2.1 k'))
      = ∑ j : Fin (L + 1), ∑ s : ZMod 2, ∑ k' : Fin (L + 1), ∑ q ∈ Sq d P₁ i,
          if (exponent d, 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧
              (P₁.1.toMultiset.sort (· ≤ ·)).length = q.2.2.length then
            ((character d * bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d P₁.1) *
              (bulkStarFamilySign θ t deg q.1 q.2.1 q.2.2 P₁.1 *
                ((q.2.2.zip (P₁.1.toMultiset.sort (· ≤ ·))).map fun p => bas.repr (τ p.1.1 p.1.2) p.2).prod *
                fx i q.2.1.1 q.2.1.2 *
                fy_part j s n q.1.1 q.1.2)) •
              eCoh ((quantumPoincareBasis Y φ).2.1 k')
          else 0 := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ =>
              Finset.sum_congr rfl fun k' _ => ?_
            rw [hsingle_sum j s, Finset.mul_sum, Finset.sum_smul]
            refine Finset.sum_congr rfl fun q _ => ?_
            split_ifs <;> simp
    _ = ∑ q ∈ Sq d P₁ i,
          if (exponent d, 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧
              (P₁.1.toMultiset.sort (· ≤ ·)).length = q.2.2.length then
            (character d * bulkStarFamilySign θ t deg q.1 q.2.1 q.2.2 P₁.1 *
              ((q.2.2.zip (P₁.1.toMultiset.sort (· ≤ ·))).map
                fun p => bas.repr (τ p.1.1 p.1.2) p.2).prod *
              fx i q.2.1.1 q.2.1.2) •
              bulkProdOrd Y bas (fun k' => decide (deg k' % 2 = 1)) B cor
                (bas i) (decide (deg i % 2 = 1))
                ((v_poly q.1.1 q.1.2).coeff n) d P₁.1
          else 0 := by
            conv_lhs => arg 2; ext j; arg 2; ext s; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hc : (exponent d, 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), m) ∧
                (P₁.1.toMultiset.sort (· ≤ ·)).length = q.2.2.length
            · simp only [ite_eq_left hc]
              rw [bulkProdOrd_right_sum Y B cor hIn, Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hrep_v, bulkProdOrd_eq_sum_bulkCorrelatorCoefficient Y φ deg hφ hunit B cor hIn i j d P₁.1,
                Finset.smul_sum, Finset.smul_sum, Finset.sum_comm]
              refine Finset.sum_congr rfl fun k' _ => ?_
              rw [ite_eq_left (hSP1_odd d P₁.1 P₁.2), smul_smul, smul_smul, ← Finset.sum_smul]
              congr 1
              rw [← hfy_sum j n q.1.1 q.1.2, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun s _ => by ring
            · simp only [ite_eq_right hc, Finset.sum_const_zero]

/-- Filtration expansion of `coeff n (coeff_fac * c_eval i j k') (val β, k) (E ν)` modulo
`F (coneBulkCoefficientLevel wt β ν)` into a finite sum over `d ∈ S_d`, `P_red ∈ S_red d`,
`r ≤ R_max`, and `Q ∈ D_fin.finsuppAntidiag r`. -/
theorem ceval_coeff_expand_general
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt db)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading] [SupercommutativeAlgebra A grading]
      (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
      (_ : IsActualConeBulkStructure data e grading 𝒜 F)
      {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
      (val : M → Λ) (E : BulkIndex[db] → J →₀ ℕ) (sgn : BulkIndex[db] → ℤ)
      (coeff : ℕ → A → Λ × ℤ → (J →₀ ℕ) → ℂ)
      (_ : ∀ (n' : ℕ) (w : A) (β' : M) (k' : ℤ) (ν' : BulkIndex[db]),
        coeff n' w (val β', k') (E ν') =
          (sgn ν' : ℂ) * laur.presentation.coefficient n' k' (coneBulkCoefficient data β' ν' (e w)))
      (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
      (pair : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → ℂ)
      (c_Y : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → A)
      (a : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) →
        ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) → ℂ)
      (h : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → ℂ)
      (v : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → A)
      (u' : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → A)
      (exp_v : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → A)
      (c_eval : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → A)
      (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
      (_ : ∀ d, Complex.exp (∑ r : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2},
        pair r (Multiplicative.ofAdd d) * h r) = character d)
      (u_split : Fin (L + 1) → A)
      (_ : ∀ r₁ r₂ : Fin (L + 1),
        u_split r₁ * u_split r₂ =
          superSwapSign (fun r : Fin (L + 1) => (deg r : ℤ)) r₁ r₂ • (u_split r₂ * u_split r₁))
      (_ : ∀ r : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2}, u_split r.1 = v r)
      (_ : ∀ r : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}, u_split r.1 = u' r)
      (_ : ∀ i j k d P_red,
        a i j k d P_red =
          if ∀ t, Odd (deg t.1) → P_red t ≤ 1 then
            bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d)
              (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P_red ⟨t, ht⟩ else 0)
          else 0)
      (_ : ∀ i j k d (P₁ : Fin (L + 1) →₀ ℕ), P₁ 0 = 0 →
        (∀ t, Odd (deg t) → P₁ t ≤ 1) →
        bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d) P₁ =
          bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d)
            (fun t => if t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P₁ t else 0) *
          evenProfileCoeff (Finset.univ.filter fun t : Fin (L + 1) => t ≠ 0 ∧ (deg t : ℤ) = 2)
            (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) = 2 then pair ⟨t, ht⟩ d else 0) P₁)
      (hred_fin : ∀ i j k d, {P_red | a i j k d P_red ≠ 0}.Finite)
      (_ : ∀ i j k m,
        {p : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) ×
            ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) |
          (a i j k p.1 p.2 * Complex.exp (∑ r, pair r p.1 * h r)) •
            (c_Y p.1 * exp_v p.1 *
              (((Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}).sort (· ≤ ·)).map
                fun r => (u' r) ^ (p.2 r)).prod) ∉ F m}.Finite)
      (_ : ∀ i j k m
        (S : Finset (Multiplicative (effectiveNumericalCurveClasses Y.over.hom) ×
          ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ))),
        (∀ p, (a i j k p.1 p.2 * Complex.exp (∑ r, pair r p.1 * h r)) •
          (c_Y p.1 * exp_v p.1 *
            (((Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}).sort (· ≤ ·)).map
              fun r => (u' r) ^ (p.2 r)).prod) ∉ F m → p ∈ S) →
        c_eval i j k - ∑ p ∈ S,
          (a i j k p.1 p.2 * Complex.exp (∑ r, pair r p.1 * h r)) •
            (c_Y p.1 * exp_v p.1 *
              (((Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}).sort (· ≤ ·)).map
                fun r => (u' r) ^ (p.2 r)).prod) ∈ F m)
      (_ : ∀ d m, ∃ N : ℕ, ∀ n ≥ N,
        exp_v d - ∑ r ∈ Finset.range n,
          ((r.factorial : ℂ)⁻¹) • (∑ l, pair l d • v l) ^ r ∈ F m)
      (i j k' : Fin (L + 1)) (β : M) (k : ℤ) (ν : BulkIndex[db]) (n : ℕ)
      (coeff_fac : A)
      (S_d : Finset (effectiveNumericalCurveClasses Y.structureMap)) (R_max : ℕ)
      (_ : ∀ (d : effectiveNumericalCurveClasses Y.structureMap)
        (P_red : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ)
        (r : ℕ) (Q : Fin (L + 1) →₀ ℕ),
        Q ∈ (Finset.univ.filter fun t : Fin (L + 1) => t ≠ 0 ∧ (deg t : ℤ) = 2).finsuppAntidiag r →
        a i j k' (Multiplicative.ofAdd d) P_red ≠ 0 →
        (d ∉ S_d ∨ R_max < r) →
        coeff n (coeff_fac * (c_Y (Multiplicative.ofAdd d) *
          superMonomial u_split ((Finsupp.equivFunOnFinite.symm fun t =>
            if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P_red ⟨t, ht⟩ else 0) + Q))) (val β, k) (E ν) = 0),
      coeff n (coeff_fac * c_eval i j k') (val β, k) (E ν) =
        ∑ d ∈ S_d, ∑ P_red ∈ (hred_fin i j k' (Multiplicative.ofAdd d)).toFinset,
          ∑ r ∈ Finset.range (R_max + 1),
            ∑ Q ∈ (Finset.univ.filter fun t : Fin (L + 1) => t ≠ 0 ∧ (deg t : ℤ) = 2).finsuppAntidiag r,
              (character d *
                bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d
                  ((Finsupp.equivFunOnFinite.symm fun t =>
                    if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P_red ⟨t, ht⟩ else 0) + Q)) *
                coeff n (coeff_fac * (c_Y (Multiplicative.ofAdd d) *
                  superMonomial u_split ((Finsupp.equivFunOnFinite.symm fun t =>
                    if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P_red ⟨t, ht⟩ else 0) + Q)))
                  (val β, k) (E ν) := by
  let := laur.commRing
  let := laur.algebra
  intro e grading _ _ 𝒜 F hstruct Λ J _ _ val E sgn coeff hcoeff_at Y L φ deg hφ
    pair c_Y a h v u' exp_v c_eval character hchar_eq u_split hu_split_super hu_split_v hu_split_u'
    ha_def hdiv_eq hred_fin hfil_fin hfil_sum hexp_v i j k' β k ν n coeff_fac S_d R_max hvanish_out
  let D_sub := {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2}
  let J_sub := {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}
  let D_fin : Finset (Fin (L + 1)) := Finset.univ.filter fun l => l ≠ 0 ∧ (deg l : ℤ) = 2
  let extRed : (J_sub → ℕ) → (Fin (L + 1) →₀ ℕ) := fun P_red =>
    Finsupp.equivFunOnFinite.symm fun r => if hr : r ≠ 0 ∧ (deg r : ℤ) ≠ 2 then P_red ⟨r, hr⟩ else 0
  let m_lvl : ℕ := coneBulkCoefficientLevel wt β ν
  have hF_two : ∀ m' : ℕ, (F m').IsTwoSided :=
    filtration_isTwoSided_of_actualConeBulk data e grading 𝒜 F hstruct
  let S_red : effectiveNumericalCurveClasses Y.structureMap → Finset (J_sub → ℕ) :=
    fun d => (hred_fin i j k' (Multiplicative.ofAdd d)).toFinset
  let S_active : Finset (Multiplicative (effectiveNumericalCurveClasses Y.over.hom) × (J_sub → ℕ)) :=
    S_d.biUnion fun d => (S_red d).image fun P_red => (Multiplicative.ofAdd d, P_red)
  let S_fil := (hfil_fin i j k' m_lvl).toFinset ∪ S_active
  have hceval_sub : c_eval i j k' - ∑ p ∈ S_fil,
      (a i j k' p.1 p.2 * Complex.exp (∑ r : D_sub, pair r p.1 * h r)) •
        (c_Y p.1 * exp_v p.1 *
          (((Finset.univ : Finset J_sub).sort (· ≤ ·)).map fun r => (u' r) ^ (p.2 r)).prod) ∈ F m_lvl :=
    hfil_sum i j k' m_lvl S_fil fun p hp =>
      Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hp)
  have hleft_sub : coeff_fac * c_eval i j k' - ∑ p ∈ S_fil,
      (a i j k' p.1 p.2 * Complex.exp (∑ r : D_sub, pair r p.1 * h r)) •
        (coeff_fac * (c_Y p.1 * (exp_v p.1 * superMonomial u_split (extRed p.2)))) ∈ F m_lvl := by
    have h1 := Ideal.mul_mem_left (F m_lvl) coeff_fac hceval_sub
    rw [mul_sub, Finset.mul_sum] at h1
    have hsum_eq : ∑ p ∈ S_fil, coeff_fac *
        ((a i j k' p.1 p.2 * Complex.exp (∑ r : D_sub, pair r p.1 * h r)) •
          (c_Y p.1 * exp_v p.1 *
            (((Finset.univ : Finset J_sub).sort (· ≤ ·)).map fun r => (u' r) ^ (p.2 r)).prod)) =
        ∑ p ∈ S_fil, (a i j k' p.1 p.2 * Complex.exp (∑ r : D_sub, pair r p.1 * h r)) •
          (coeff_fac * (c_Y p.1 * (exp_v p.1 * superMonomial u_split (extRed p.2)))) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_smul_comm, mul_assoc (c_Y p.1), monomial_uPrime_eq_superMonomial 0 deg u' u_split hu_split_u' p.2]
    rwa [hsum_eq] at h1
  have hstep1 : coeff n (coeff_fac * c_eval i j k') (val β, k) (E ν) =
      ∑ p ∈ S_fil,
        (a i j k' p.1 p.2 * Complex.exp (∑ r : D_sub, pair r p.1 * h r)) *
          coeff n (coeff_fac * (c_Y p.1 * (exp_v p.1 * superMonomial u_split (extRed p.2))))
            (val β, k) (E ν) := by
    have hcb := coneBulkCoefficient_eq_sum_of_sub_mem_filtration data e grading 𝒜 F hstruct
      β ν S_fil _ (coeff_fac * c_eval i j k') hleft_sub
    rw [hcoeff_at n _ β k ν, hcb, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, map_smul, map_smul, smul_eq_mul, hcoeff_at n _ β k ν]
    ring
  have hstep2 : ∀ p ∈ S_fil,
      (a i j k' p.1 p.2 * Complex.exp (∑ r : D_sub, pair r p.1 * h r)) *
        coeff n (coeff_fac * (c_Y p.1 * (exp_v p.1 * superMonomial u_split (extRed p.2))))
          (val β, k) (E ν) =
      if p ∈ S_active then
        ∑ r ∈ Finset.range (R_max + 1), ∑ Q ∈ D_fin.finsuppAntidiag r,
          (character (Multiplicative.toAdd p.1) *
            bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' (Multiplicative.toAdd p.1)
              (extRed p.2 + Q)) *
            coeff n (coeff_fac * (c_Y p.1 * superMonomial u_split (extRed p.2 + Q)))
              (val β, k) (E ν)
      else 0 := by
    intro p _
    let d := Multiplicative.toAdd p.1
    have hp1_eq : p.1 = Multiplicative.ofAdd d := rfl
    let pair_ext : Fin (L + 1) → ℂ := fun r =>
      if hr : r ≠ 0 ∧ (deg r : ℤ) = 2 then pair ⟨r, hr⟩ p.1 else 0
    have hDeven : ∀ r ∈ D_fin, ¬ Odd ((deg r : ℤ)) := fun r hr => by
      have h2 : (deg r : ℤ) = 2 := (Finset.mem_filter.mp hr).2.2
      rw [h2]; decide
    have hsum_div : ∑ r ∈ D_fin, pair_ext r • u_split r = ∑ r : D_sub, pair r p.1 • v r := by
      rw [Finset.sum_subtype D_fin (p := fun r => r ≠ 0 ∧ (deg r : ℤ) = 2)
        (fun r => by simp [D_fin]) (fun r => pair_ext r • u_split r)]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [pair_ext]
      rw [dite_eq_left r.2, hu_split_v r]
    obtain ⟨N_p, hNp⟩ := hexp_v p.1 m_lvl
    let n_p : ℕ := max N_p R_max
    have hexp_mem : exp_v p.1 * superMonomial u_split (extRed p.2) -
        ∑ r ∈ Finset.range (n_p + 1), ∑ Q ∈ D_fin.finsuppAntidiag r,
          evenProfileCoeff D_fin pair_ext Q • superMonomial u_split (extRed p.2 + Q) ∈ F m_lvl := by
      have h1 : exp_v p.1 - ∑ r ∈ Finset.range (n_p + 1),
          ((r.factorial : ℂ)⁻¹) • (∑ q ∈ D_fin, pair_ext q • u_split q) ^ r ∈ F m_lvl := by
        rw [hsum_div]
        exact hNp (n_p + 1) (le_trans (le_max_left N_p R_max) (Nat.le_succ _))
      have h2 := (hF_two m_lvl).mul_mem_of_left (superMonomial u_split (extRed p.2)) h1
      rw [sub_mul, truncExp_mul_superMonomial (fun r : Fin (L + 1) => (deg r : ℤ)) u_split
        hu_split_super D_fin hDeven pair_ext (extRed p.2) n_p] at h2
      exact h2
    have hmul_mem : coeff_fac * (c_Y p.1 * (exp_v p.1 * superMonomial u_split (extRed p.2))) -
        ∑ r ∈ Finset.range (n_p + 1), ∑ Q ∈ D_fin.finsuppAntidiag r,
          evenProfileCoeff D_fin pair_ext Q •
            (coeff_fac * (c_Y p.1 * superMonomial u_split (extRed p.2 + Q))) ∈ F m_lvl := by
      have h1 := Ideal.mul_mem_left (F m_lvl) (coeff_fac * c_Y p.1) hexp_mem
      rw [mul_sub, mul_assoc coeff_fac (c_Y p.1), Finset.mul_sum] at h1
      have hsum_eq : ∑ r ∈ Finset.range (n_p + 1), (coeff_fac * c_Y p.1) *
          ∑ Q ∈ D_fin.finsuppAntidiag r,
            evenProfileCoeff D_fin pair_ext Q • superMonomial u_split (extRed p.2 + Q) =
          ∑ r ∈ Finset.range (n_p + 1), ∑ Q ∈ D_fin.finsuppAntidiag r,
            evenProfileCoeff D_fin pair_ext Q •
              (coeff_fac * (c_Y p.1 * superMonomial u_split (extRed p.2 + Q))) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ => ?_
        rw [mul_smul_comm, mul_assoc coeff_fac (c_Y p.1)]
      rwa [hsum_eq] at h1
    have hexp_coeff : coeff n (coeff_fac * (c_Y p.1 * (exp_v p.1 * superMonomial u_split (extRed p.2))))
        (val β, k) (E ν) =
        ∑ r ∈ Finset.range (n_p + 1), ∑ Q ∈ D_fin.finsuppAntidiag r,
          evenProfileCoeff D_fin pair_ext Q *
            coeff n (coeff_fac * (c_Y p.1 * superMonomial u_split (extRed p.2 + Q)))
              (val β, k) (E ν) := by
      have hcb := coneBulkCoefficient_eq_sum_of_sub_mem_filtration data e grading 𝒜 F hstruct
        β ν (Finset.range (n_p + 1))
        (fun r => ∑ Q ∈ D_fin.finsuppAntidiag r,
          evenProfileCoeff D_fin pair_ext Q •
            (coeff_fac * (c_Y p.1 * superMonomial u_split (extRed p.2 + Q))))
        (coeff_fac * (c_Y p.1 * (exp_v p.1 * superMonomial u_split (extRed p.2))))
        hmul_mem
      rw [hcoeff_at n _ β k ν, hcb, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_sum, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ => ?_
      rw [map_smul, map_smul, map_smul, smul_eq_mul, hcoeff_at n _ β k ν]
      ring
    rw [hexp_coeff, Finset.mul_sum]
    by_cases hp_act : p ∈ S_active
    · rw [ite_eq_left hp_act]
      have hsub_rng : Finset.range (R_max + 1) ⊆ Finset.range (n_p + 1) :=
        Finset.range_mono (Nat.succ_le_succ (le_max_right N_p R_max))
      rw [← Finset.sum_subset hsub_rng]
      · refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q hQ => ?_
        have hP_red_mem : p.2 ∈ S_red d := by
          rcases Finset.mem_biUnion.mp hp_act with ⟨d', _, hmem'⟩
          rcases Finset.mem_image.mp hmem' with ⟨P', hP', heq⟩
          have hd' : d' = d := congrArg (fun x : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) × (J_sub → ℕ) => Multiplicative.toAdd x.1) heq
          have hP'' : P' = p.2 := congrArg Prod.snd heq
          rw [← hd', ← hP'']; exact hP'
        have ha_ne : a i j k' p.1 p.2 ≠ 0 := (Set.Finite.mem_toFinset _).mp hP_red_mem
        have ha_odd : ∀ t : J_sub, Odd (deg t.1) → p.2 t ≤ 1 := by
          rw [ha_def] at ha_ne
          by_contra hnot; rw [ite_eq_right hnot] at ha_ne; exact ha_ne rfl
        have hQ_out : ∀ t : Fin (L + 1), ¬ (t ≠ 0 ∧ (deg t : ℤ) = 2) → Q t = 0 := by
          intro t ht
          by_contra hne
          exact ht (Finset.mem_filter.mp ((Finset.mem_finsuppAntidiag'.mp hQ).2
            (Finsupp.mem_support_iff.mpr hne))).2
        have hP1_0 : (extRed p.2 + Q) 0 = 0 := by
          rw [Finsupp.add_apply]
          have h1 : extRed p.2 0 = 0 := by simp [extRed]
          have h2 : Q 0 = 0 := hQ_out 0 (fun h => h.1 rfl)
          rw [h1, h2]
        have hP1_odd : ∀ t, Odd (deg t) → (extRed p.2 + Q) t ≤ 1 := by
          intro t ht
          rw [Finsupp.add_apply]
          have hQ0 : Q t = 0 := hQ_out t (fun h => by
            have h2 : deg t = 2 := by exact_mod_cast h.2
            rw [h2] at ht; exact absurd ht (by decide))
          rw [hQ0, add_zero]
          simp only [extRed, Finsupp.equivFunOnFinite_symm_apply_apply]
          split_ifs with hsub
          · exact ha_odd ⟨t, hsub⟩ ht
          · omega
        have hdiv := hdiv_eq i j k' p.1 (extRed p.2 + Q) hP1_0 hP1_odd
        have hred_eq : (fun t => if t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then (extRed p.2 + Q) t else 0) =
            (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then p.2 ⟨t, ht⟩ else 0) := by
          funext t
          by_cases ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2
          · rw [ite_eq_left ht, dite_eq_left ht, Finsupp.add_apply]
            simp only [extRed, Finsupp.equivFunOnFinite_symm_apply_apply, dite_eq_left ht]
            rw [hQ_out t (fun h => ht.2 h.2), add_zero]
          · rw [ite_eq_right ht, dite_eq_right ht]
        have heven_eq : evenProfileCoeff D_fin pair_ext (extRed p.2 + Q) =
            evenProfileCoeff D_fin pair_ext Q := by
          rw [evenProfileCoeff_def, evenProfileCoeff_def]
          refine Finset.prod_congr rfl fun t ht => ?_
          have ht' := (Finset.mem_filter.mp ht).2
          have h0 : (extRed p.2) t = 0 := by
            simp only [extRed, Finsupp.equivFunOnFinite_symm_apply_apply]
            rw [dite_eq_right (fun h => h.2 ht'.2)]
          rw [Finsupp.add_apply, h0, zero_add]
        rw [heven_eq, hred_eq] at hdiv
        have ha_val : a i j k' p.1 p.2 =
            bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d
              (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then p.2 ⟨t, ht⟩ else 0) := by
          rw [ha_def, ite_eq_left ha_odd]
        rw [hp1_eq] at hdiv ⊢
        rw [hchar_eq d]
        calc (a i j k' (Multiplicative.ofAdd d) p.2 * character d) *
              (evenProfileCoeff D_fin pair_ext Q *
                coeff n (coeff_fac * (c_Y (Multiplicative.ofAdd d) *
                  superMonomial u_split (extRed p.2 + Q))) (val β, k) (E ν))
            = (character d * (a i j k' (Multiplicative.ofAdd d) p.2 *
                evenProfileCoeff D_fin pair_ext Q)) *
              coeff n (coeff_fac * (c_Y (Multiplicative.ofAdd d) *
                superMonomial u_split (extRed p.2 + Q))) (val β, k) (E ν) := by ring
          _ = _ := by
                rw [← hp1_eq, ha_val, hp1_eq]
                exact congrArg (fun z => (character d * z) * _) hdiv.symm
      · intro r _ hr
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun Q hQ => ?_
        by_cases ha0 : a i j k' p.1 p.2 = 0
        · rw [ha0, zero_mul, zero_mul]
        · have hr_gt : R_max < r := by rw [Finset.mem_range] at hr; omega
          rw [hp1_eq, hvanish_out d p.2 r Q hQ ha0 (Or.inr hr_gt), mul_zero, mul_zero]
    · rw [ite_eq_right hp_act]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun Q hQ => ?_
      by_cases ha0 : a i j k' p.1 p.2 = 0
      · rw [ha0, zero_mul, zero_mul]
      · have hd_not : d ∉ S_d := fun hd_mem => hp_act <|
          Finset.mem_biUnion.mpr ⟨d, hd_mem,
            Finset.mem_image.mpr ⟨p.2, (Set.Finite.mem_toFinset _).mpr ha0, rfl⟩⟩
        rw [hp1_eq, hvanish_out d p.2 r Q hQ ha0 (Or.inl hd_not), mul_zero, mul_zero]
  rw [hstep1, Finset.sum_congr rfl hstep2]
  have hfilt_sum : (∑ p ∈ S_fil, if p ∈ S_active then
      ∑ r ∈ Finset.range (R_max + 1), ∑ Q ∈ D_fin.finsuppAntidiag r,
        (character (Multiplicative.toAdd p.1) *
          bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' (Multiplicative.toAdd p.1)
            (extRed p.2 + Q)) *
          coeff n (coeff_fac * (c_Y p.1 * superMonomial u_split (extRed p.2 + Q)))
            (val β, k) (E ν)
      else 0) =
    ∑ p ∈ S_active,
      ∑ r ∈ Finset.range (R_max + 1), ∑ Q ∈ D_fin.finsuppAntidiag r,
        (character (Multiplicative.toAdd p.1) *
          bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' (Multiplicative.toAdd p.1)
            (extRed p.2 + Q)) *
          coeff n (coeff_fac * (c_Y p.1 * superMonomial u_split (extRed p.2 + Q)))
            (val β, k) (E ν) := by
    rw [← Finset.sum_subset (Finset.subset_union_right : S_active ⊆ S_fil)]
    · exact Finset.sum_congr rfl fun p hp => ite_eq_left hp
    · intro p _ hp; exact ite_eq_right hp
  rw [hfilt_sum]
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_image]
    · rfl
    · intro P₁ _ P₂ _ h; exact congrArg Prod.snd h
  · intro d₁ _ d₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
    exact hne (congrArg (fun x : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) × (J_sub → ℕ) => Multiplicative.toAdd x.1) heq).symm

/-- General algebraic and cone-bulk assembly for `ParameterSubstitutionData.evaluatedProduct_coefficients`:
over arbitrary cone-bulk completion data, an actual cone-bulk structure, a filtered admissible
substitution, and ordinary fundamental solution inputs, the coefficient family of `star x y` equals
the `bulkStarFamily` coefficient family. -/
theorem evaluatedProduct_coefficients_general
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt db)
    (hwt_pos : ∀ m : M, m ≠ 0 → 0 < wt m)
    (hwt_fin : ∀ B : ℝ, {m : M | wt m < B}.Finite)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading] [SupercommutativeAlgebra A grading]
      (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (F : ℕ → Ideal A)
      (_ : IsActualConeBulkStructure data e grading 𝒜 F)
      {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
      (val : M → Λ) (_ : Function.Injective val) (_ : ∀ x y : M, val (x + y) = val x + val y)
      (enum : J ≃ {a : ℕ // 0 < a})
      (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
      (_ : φ 0 = DirectSum.of _ 0
        (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
      (𝒱 : ZMod 2 → Submodule ℂ Hℂ[Y]) [DirectSum.Decomposition 𝒱]
      (BA : (A ⊗[ℂ] Hℂ[Y]) →+ (A ⊗[ℂ] Hℂ[Y]) →+ A)
      (pair : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → ℂ)
      (c_Y : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → A)
      (a : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) →
        ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) → ℂ)
      (u : Fin (L + 1) → A)
      (h : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → ℂ)
      (v : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → A)
      (u' : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → A)
      (exp_v : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → A)
      (c_eval : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → A)
      (star : (A ⊗[ℂ] Hℂ[Y]) →+ (A ⊗[ℂ] Hℂ[Y]) →+ (A ⊗[ℂ] Hℂ[Y]))
      (_ :
        haveI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
        filteredActualQuantumCoefficientSubstitution grading 𝒜 𝒱 F
          (quantumPoincareBasis Y φ).1 0 (fun j => (deg j : ℤ))
          (quantumPoincareBasis Y φ).2.2 (quantumPoincareBasis Y φ).2.1
          BA pair c_Y a u h v u' exp_v c_eval star)
      (_ : ∀ i j k d P_red,
        a i j k d P_red =
          if ∀ t, Odd (deg t.1) → P_red t ≤ 1 then
            bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d)
              (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P_red ⟨t, ht⟩ else 0)
          else 0)
      (_ : ∀ i j k d (P₁ : Fin (L + 1) →₀ ℕ), P₁ 0 = 0 →
        (∀ t, Odd (deg t) → P₁ t ≤ 1) →
        bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d) P₁ =
          bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d)
            (fun t => if t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P₁ t else 0) *
          evenProfileCoeff (Finset.univ.filter fun t : Fin (L + 1) => t ≠ 0 ∧ (deg t : ℤ) = 2)
            (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) = 2 then pair ⟨t, ht⟩ d else 0) P₁)
      (_ : ∀ i j k d, {P_red | a i j k d P_red ≠ 0}.Finite)
      (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ),
      let coeff (n : ℕ) (w : A) (l : Λ × ℤ) (m : J →₀ ℕ) : ℂ :=
        let m' := Finsupp.domCongr enum m
        if hl : l.1 ∈ Set.range val then
          if ∃ j, Odd (db (enum j)) ∧ 1 < m j then 0 else
            (bulkKoszulSign (fun b => (db b : ℤ)) (enum ∘ (m.toMultiset.sort (· ≤ ·)).get) : ℂ) *
              laur.presentation.coefficient n l.2
                (coneBulkCoefficient data (Classical.choose hl)
                  (m'.subtypeDomain (fun b => Even (db b)),
                    m'.support.subtype (fun b => Odd (db b))) (e w))
        else 0
      let HY := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
      let eCoh : Hℂ[Y] ≃ₗ[ℂ] HY := DirectSum.congrLinearEquiv fun n =>
        (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
      let bas : Module.Basis (Fin (L + 1)) ℂ HY := (quantumPoincareBasis Y φ).1.map eCoh
      let bA := Algebra.TensorProduct.basis A (quantumPoincareBasis Y φ).1
      let fam (f : A ⊗[ℂ] Hℂ[Y]) (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ) : HY :=
        ∑ i, coeff n (bA.repr f i) l m • bas i
      (∀ d n l m, coeff n (c_Y (Multiplicative.ofAdd d)) l m =
        if n = 0 ∧ l = exponent d ∧ m = 0 then 1 else 0) →
      (∀ i, i ≠ 0 → ∀ n, n ≠ 0 → ∀ l m, coeff n (u i) l m = 0) →
      ∀ (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
        (_ : ∀ d, character d = Complex.exp (∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2},
          pair l (Multiplicative.ofAdd d) * coeff 0 (u l.1) 0 0))
        (B : HY ≃ₗ[ℂ] Module.Dual ℂ HY)
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HY → Module.Dual ℂ HY)
        (_ : OrdinaryFundamentalSolutionInputs Y B cor)
        (τ : Λ × ℤ → (J →₀ ℕ) → HY)
        (_ : ∀ i, i ≠ 0 → ∀ l m, bas.repr (τ l m) i =
          coeff 0 (u i) l m - if deg i = 2 ∧ l = 0 ∧ m = 0 then coeff 0 (u i) 0 0 else 0)
        (t : ℤ) (x y : A ⊗[ℂ] Hℂ[Y])
        (_ : ∀ i, bA.repr x i ∈ 𝒜 ((t : ZMod 2) + (deg i : ZMod 2)))
        (_ : ∀ n l m, n ≠ 0 → fam x n l m = 0)
        (v_poly : Λ × ℤ → (J →₀ ℕ) → Polynomial HY)
        (_ : ∀ l m n, (v_poly l m).coeff n = fam y n l m)
        (l : Λ × ℤ) (m : J →₀ ℕ) (n : ℕ), (∀ j, Odd (db (enum j)) → m j ≤ 1) →
        (∃ S_d : Finset (effectiveNumericalCurveClasses Y.structureMap),
          ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (i j k' : Fin (L + 1)) (n' : ℕ)
            (ψ φ' : (Λ × ℤ) × (J →₀ ℕ)) (P₁ : Fin (L + 1) →₀ ℕ) (Λ₁ : List ((Λ × ℤ) × (J →₀ ℕ))),
            P₁ 0 = 0 →
            (∀ r, Odd (deg r) → P₁ r ≤ 1) →
            (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
            (exponent d, (0 : J →₀ ℕ)) + ψ + φ' + Λ₁.sum = (l, m) →
            a i j k' (Multiplicative.ofAdd d) (fun r => P₁ r.1) ≠ 0 →
            coeff n' (bA.repr y j) ψ.1 ψ.2 ≠ 0 →
            coeff 0 (bA.repr x i) φ'.1 φ'.2 ≠ 0 →
            ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => bas.repr (τ p.1.1 p.1.2) p.2).prod ≠ 0 →
            d ∈ S_d) →
        fam (star x y) n l m =
          (bulkStarFamily Y (fun a : J => 2 - (db (enum a) : ℤ)) exponent character bas deg B cor τ t
            (fam x 0) v_poly l m).coeff n := by
  let := laur.commRing
  let := laur.algebra
  intro e grading _ _ 𝒜 _ F hstruct Λ J _ _ val hval hvadd enum Y L φ deg hφ hunit 𝒱 _ BA pair
    c_Y a u h v u' exp_v c_eval star hfil ha_def hdiv_eq hred_fin exponent
  have : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
  intro coeff HY eCoh bas bA fam hexp hu_zfree character hchar B cor hIn τ hτ
    t x y hx_par hx_zfree v_poly hv_poly l m n hm hSd
  -- Unpack filteredActualQuantumCoefficientSubstitution
  obtain ⟨_, _, _, _, hdeg0_val, hgr_par, hsuper, hφ_mem, _, _, _, _, _, hdiv_split,
    hnondiv_split, hv_nil, _, hexp_v, _, hfil_fin, hfil_sum, hstar_tmul, _, hstar_unit, _⟩ :=
    Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution.unfolding hfil
  -- Basic enumeration and Koszul sign setup
  let θ : J → ℤ := fun j => 2 - (db (enum j) : ℤ)
  have hθ_apply : ∀ a : {k : ℕ // 0 < k}, θ (enum.symm a) = 2 - (db a : ℤ) := fun a => by
    simp [θ]
  have hθodd : ∀ j : J, Odd (θ j) ↔ Odd (db (enum j)) := fun j => by
    dsimp only [θ]
    rw [Int.odd_sub]
    have h2 : ¬ Odd (2 : ℤ) := by decide
    simp [h2, Int.even_natCast]
  let E : BulkIndex[db] → J →₀ ℕ := fun ν =>
    ν.1.sum (fun a k => Finsupp.single (enum.symm a.val) k) +
      ∑ a ∈ ν.2, Finsupp.single (enum.symm a.val) 1
  let sgn : BulkIndex[db] → ℤ := fun ν =>
    bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map fun a => enum.symm a.val).get
  have hval0 : val 0 = 0 := by
    have h0 := hvadd 0 0; rw [add_zero] at h0
    exact add_left_cancel (a := val 0) (by simpa using h0.symm)
  have hE0 : E (0, ∅) = 0 := by simp [E]
  have hsgn0 : sgn (0, ∅) = 1 := by
    dsimp only [sgn]
    rw [bulkKoszulSign.eq_def]
    simp
  have hEinj : Function.Injective E := fun ν₁ ν₂ h => enumerationExponent_injective db enum.symm h
  have hEsurj : ∀ m' : J →₀ ℕ, (∀ j, Odd (db (enum j)) → m' j ≤ 1) → ∃ ν : BulkIndex[db], E ν = m' := by
    intro m' hm'
    exact (mem_range_enumerationExponent_iff db enum.symm m').mpr fun a ha =>
      hm' (enum.symm a) (by simpa using ha)
  have hsgn_ne : ∀ ν : BulkIndex[db], (sgn ν : ℂ) ≠ 0 := fun ν => by
    dsimp only [sgn]
    rw [bulkKoszulSign_pow_eq]
    exact_mod_cast pow_ne_zero _ (by norm_num : (-1 : ℤ) ≠ 0)
  -- Key evaluation of `coeff` at `((val β', k'), E ν')`
  have hcoeff_at : ∀ (n' : ℕ) (w : A) (β' : M) (k' : ℤ) (ν' : BulkIndex[db]),
      coeff n' w (val β', k') (E ν') =
        (sgn ν' : ℂ) * laur.presentation.coefficient n' k' (coneBulkCoefficient data β' ν' (e w)) := by
    intro n' w β' k' ν'
    dsimp only [coeff]
    have hmem : val β' ∈ Set.range val := ⟨β', rfl⟩
    rw [dite_eq_left hmem]
    have hch : Classical.choose hmem = β' := hval (Classical.choose_spec hmem)
    rw [hch]
    have hnot_gt : ¬ ∃ j, Odd (db (enum j)) ∧ 1 < (E ν') j := by
      rintro ⟨j, hj, hgt⟩
      have hle : (E ν') j ≤ 1 := by
        have hraw := (mem_range_enumerationExponent_iff db enum.symm (E ν')).mp ⟨ν', rfl⟩
          (enum j) hj
        simpa using hraw
      omega
    rw [ite_eq_right hnot_gt]
    have hsign_eq : bulkKoszulSign (fun b => (db b : ℤ))
        (enum ∘ ((E ν').toMultiset.sort (· ≤ ·)).get) = sgn ν' :=
      bulkKoszulSign_enum_eq db enum θ (fun j => rfl) ν'
    have hsub_even : (Finsupp.domCongr enum (E ν')).subtypeDomain (fun b => Even (db b)) = ν'.1 := by
      ext a
      rw [Finsupp.subtypeDomain_apply, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_apply]
      exact enumerationExponent_apply_even db enum.symm ν' a
    have hsub_odd : (Finsupp.domCongr enum (E ν')).support.subtype (fun b => Odd (db b)) = ν'.2 := by
      ext a
      rw [Finset.mem_subtype, Finsupp.mem_support_iff, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_apply, enumerationExponent_apply_odd db enum.symm ν' a]
      by_cases ha : a ∈ ν'.2 <;> simp [ha]
    rw [hsign_eq, hsub_even, hsub_odd]
  have hcoeff_out : ∀ (n' : ℕ) (w : A) (l' : Λ × ℤ) (m' : J →₀ ℕ),
      l'.1 ∉ Set.range val → coeff n' w l' m' = 0 := by
    intro n' w l' m' hl
    dsimp only [coeff]
    exact dite_eq_right hl
  have hcoeff_add : ∀ n' w₁ w₂ l' m', coeff n' (w₁ + w₂) l' m' = coeff n' w₁ l' m' + coeff n' w₂ l' m' := by
    intro n' w₁ w₂ l' m'
    dsimp only [coeff]
    split_ifs <;> simp [map_add, mul_add]
  have hcoeff_smul : ∀ n' (c : ℂ) w l' m', coeff n' (c • w) l' m' = c * coeff n' w l' m' := by
    intro n' c w l' m'
    dsimp only [coeff]
    split_ifs <;> simp [map_smul, smul_eq_mul]; ring
  have hcoeff_zero : ∀ n' l' m', coeff n' 0 l' m' = 0 := by
    intro n' l' m'
    dsimp only [coeff]
    split_ifs <;> simp
  have hcoeff_sum : ∀ {α : Type} (s : Finset α) (f : α → A) n' l' m',
      coeff n' (∑ a ∈ s, f a) l' m' = ∑ a ∈ s, coeff n' (f a) l' m' := by
    intro α s f n' l' m'
    induction s using Finset.cons_induction with
    | empty => simp [hcoeff_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, hcoeff_add, ih]
  -- Extract `exponent d` inside `Set.range val`
  have hexp_rng : ∀ d : effectiveNumericalCurveClasses Y.structureMap,
      (exponent d).1 ∈ Set.range val := by
    intro d
    by_contra hnot
    have h1 := hexp d 0 (exponent d) 0
    rw [hcoeff_out 0 _ (exponent d) 0 hnot, ite_eq_left ⟨rfl, rfl, rfl⟩] at h1
    exact zero_ne_one h1
  -- Case 1: `l.1 ∉ Set.range val`: both sides vanish!
  by_cases hl_rng : l.1 ∈ Set.range val
  swap
  · have hLHS0 : fam (star x y) n l m = 0 := by
      dsimp only [fam]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [hcoeff_out n _ l m hl_rng, zero_smul]
    have hRHS0 : (bulkStarFamily Y θ exponent character bas deg B cor τ t (fam x 0) v_poly l m).coeff n = 0 := by
      rw [bulkStarFamily_def]
      refine (congrArg (fun p : Polynomial HY => p.coeff n)
        (finsum_eq_zero_of_forall_eq_zero fun s => ?_)).trans (Polynomial.coeff_zero n)
      by_cases hcond : (exponent s.1, 0) + s.2.1 + s.2.2.1 + s.2.2.2.1.sum = (l, m) ∧
          (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.2.1.length
      · rw [ite_eq_left hcond]
        by_cases hP0 : 0 < s.2.2.2.2.1 0
        · have hv0 := hv_poly s.2.1.1 s.2.1.2 s.2.2.2.2.2.2
          rw [hv0, bulkProdOrd_right_sum Y B cor hIn]
          have hsum0 : ∑ r : Fin (L + 1),
              bas.repr (fam y s.2.2.2.2.2.2 s.2.1.1 s.2.1.2) r •
                bulkProdOrd Y bas (fun k' => decide (deg k' % 2 = 1)) B cor
                  (bas s.2.2.2.2.2.1) (decide (deg s.2.2.2.2.2.1 % 2 = 1))
                  (bas r) s.1 s.2.2.2.2.1 = 0 :=
            Finset.sum_eq_zero fun r _ => by
              rw [bulkProdOrd_eq_zero_of_unit Y φ deg hφ hunit B cor hIn _ r s.1 _ hP0, smul_zero]
          rw [hsum0, Polynomial.monomial_zero_right, smul_zero]
        · have hP0' : s.2.2.2.2.1 0 = 0 := Nat.eq_zero_of_not_pos hP0
          by_cases hψ : s.2.1.1.1 ∈ Set.range val
          · by_cases hφ' : s.2.2.1.1.1 ∈ Set.range val
            · by_cases hΛ : ∀ b ∈ s.2.2.2.1, b.1.1 ∈ Set.range val
              · exfalso
                apply hl_rng
                have hsum_rng : ∀ ls : List ((Λ × ℤ) × (J →₀ ℕ)),
                    (∀ b ∈ ls, b.1.1 ∈ Set.range val) → ls.sum.1.1 ∈ Set.range val := by
                  intro ls
                  induction ls with
                  | nil => intro _; exact ⟨0, hval0⟩
                  | cons b rest ih =>
                    intro h
                    obtain ⟨β1, hβ1⟩ := h b (List.mem_cons_self ..)
                    obtain ⟨β2, hβ2⟩ := ih (fun x hx => h x (List.mem_cons_of_mem b hx))
                    exact ⟨β1 + β2, by rw [hvadd, hβ1, hβ2]; rfl⟩
                obtain ⟨β1, hβ1⟩ := hexp_rng s.1
                obtain ⟨β2, hβ2⟩ := hψ
                obtain ⟨β3, hβ3⟩ := hφ'
                obtain ⟨β4, hβ4⟩ := hsum_rng s.2.2.2.1 hΛ
                refine ⟨β1 + β2 + β3 + β4, ?_⟩
                rw [hvadd, hvadd, hvadd, hβ1, hβ2, hβ3, hβ4]
                have h1 := congrArg (fun q : (Λ × ℤ) × (J →₀ ℕ) => q.1.1) hcond.1
                simpa using h1
              · push Not at hΛ
                obtain ⟨b, hb, hbrng⟩ := hΛ
                obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hb
                have hza : a < (s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).length := by
                  simp [hcond.2, ha]
                let idx := (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))[a]'(by omega)
                have hidx0 : idx ≠ 0 := by
                  intro h0
                  have hmem : (0 : Fin (L + 1)) ∈ s.2.2.2.2.1.toMultiset.sort (· ≤ ·) :=
                    h0 ▸ List.getElem_mem (by omega)
                  rw [Multiset.mem_sort, Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hmem
                  exact hmem hP0'
                have hτ0 : bas.repr (τ s.2.2.2.1[a].1 s.2.2.2.1[a].2) idx = 0 := by
                  rw [hτ idx hidx0, hcoeff_out 0 _ _ _ hbrng]
                  have hne0 : s.2.2.2.1[a].1 ≠ 0 := fun h0 => hbrng ⟨0, by rw [hval0, h0]; rfl⟩
                  simp [hne0]
                have hprod0 : ((s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                    fun p => (bas.repr (τ p.1.1 p.1.2)) p.2).prod = 0 := by
                  refine List.prod_eq_zero (List.mem_map.mpr ⟨(s.2.2.2.1[a], idx), ?_, hτ0⟩)
                  have hget : (s.2.2.2.1.zip (s.2.2.2.2.1.toMultiset.sort (· ≤ ·)))[a] =
                      (s.2.2.2.1[a], idx) := by simp [idx]
                  rw [← hget]
                  exact List.getElem_mem hza
                rw [hprod0, mul_zero, zero_mul, zero_smul]
            · have hx0 : fam x 0 s.2.2.1.1 s.2.2.1.2 = 0 := by
                dsimp only [fam]
                exact Finset.sum_eq_zero fun r _ => by rw [hcoeff_out 0 _ _ _ hφ', zero_smul]
              rw [hx0, map_zero, Finsupp.zero_apply, mul_zero, zero_smul]
          · have hy0 : (v_poly s.2.1.1 s.2.1.2).coeff s.2.2.2.2.2.2 = 0 := by
              rw [hv_poly]
              dsimp only [fam]
              exact Finset.sum_eq_zero fun r _ => by rw [hcoeff_out _ _ _ _ hψ, zero_smul]
            rw [hy0, bulkProdOrd_right_sum Y B cor hIn]
            simp
      · rw [ite_eq_right hcond]
    rw [hLHS0, hRHS0]
  -- Case 2: `l.1 ∈ Set.range val`: write `l = (val β, k)` and `m = E ν`!
  obtain ⟨β, hβ⟩ := hl_rng
  obtain ⟨ν, hν⟩ := hEsurj m hm
  have hl_eq : l = (val β, l.2) := Prod.ext hβ.symm rfl
  rw [hl_eq, ← hν] at hSd ⊢
  set k : ℤ := l.2
  -- Laurent multiplication & support properties
  have hS := laurentCoefficient_mul du laur
  have hsup := laurentCoefficient_support du hdu laur
  have hbd : ∀ s : laur.carrier, ∃ b : ℤ, ∀ a < b, ∀ z : ℕ,
      laur.presentation.coefficient z a s = 0 := fun s => (hsup s).1
  have hfinz : ∀ s k', {z : ℕ | laur.presentation.coefficient z k' s ≠ 0}.Finite :=
    fun s k' => (hsup s).2 k'
  -- Set up `u_split`, `h = coeff 0 (u l.1) 0 0`, and `coeff 0 (u_split i) = bas.repr (τ ...) i`
  let D_sub := {i : Fin (L + 1) // i ≠ 0 ∧ (deg i : ℤ) = 2}
  let J_sub := {i : Fin (L + 1) // i ≠ 0 ∧ (deg i : ℤ) ≠ 2}
  let D_fin : Finset (Fin (L + 1)) := Finset.univ.filter fun i => i ≠ 0 ∧ (deg i : ℤ) = 2
  let u_split : Fin (L + 1) → A := fun i =>
    if hi1 : i ≠ 0 ∧ (deg i : ℤ) = 2 then v ⟨i, hi1⟩
    else if hi2 : i ≠ 0 ∧ (deg i : ℤ) ≠ 2 then u' ⟨i, hi2⟩
    else 0
  -- Apply `divisorSplit_const_eq_coeff` to each divisor coordinate `l : D_sub`
  have hdiv_props : ∀ i : D_sub,
      coneBulkCoefficient data 0 (0, ∅) (e (v i)) = 0 ∧
      h i = laur.presentation.coefficient 0 0 (coneBulkCoefficient data 0 (0, ∅) (e (u i.1))) ∧
      ∀ (n' : ℕ) (k' : ℤ) (c' : M) (mb : BulkIndex[db]),
        laur.presentation.coefficient n' k' (coneBulkCoefficient data c' mb (e (v i))) =
          laur.presentation.coefficient n' k' (coneBulkCoefficient data c' mb (e (u i.1))) -
            if n' = 0 ∧ k' = 0 ∧ c' = 0 ∧ mb = (0, ∅) then h i else 0 := by
    intro i
    refine divisorSplit_const_eq_coeff (ne_of_lt hdu) laur data e grading 𝒜 F hstruct hwt_pos
      (u i.1) (v i) (h i) (hdiv_split i).1 (hdiv_split i).2 (hv_nil i) ?_
    intro m' hm' k'
    have h0 := hu_zfree i.1 i.2.1 m' (Nat.ne_of_gt hm') (val 0, k') (E (0, ∅))
    rw [hcoeff_at m' (u i.1) 0 k' (0, ∅), hsgn0, Int.cast_one, one_mul] at h0
    exact h0
  have hh_eq_coeff : ∀ i : D_sub, h i = coeff 0 (u i.1) 0 0 := by
    intro i
    rw [(hdiv_props i).2.1]
    have h0 := hcoeff_at 0 (u i.1) 0 0 (0, ∅)
    rw [hsgn0, Int.cast_one, one_mul, hval0, hE0] at h0
    exact h0.symm
  have hchar_eq : ∀ d : effectiveNumericalCurveClasses Y.structureMap,
      Complex.exp (∑ i : D_sub, pair i (Multiplicative.ofAdd d) * h i) = character d := by
    intro d
    rw [hchar d]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [hh_eq_coeff i]
  have hu_split_zfree : ∀ (i : Fin (L + 1)) (z' : ℕ), 0 < z' → ∀ (k' : ℤ) (β' : M) (ν' : BulkIndex[db]),
      laur.presentation.coefficient z' k' (coneBulkCoefficient data β' ν' (e (u_split i))) = 0 := by
    intro i z' hz' k' β' ν'
    dsimp only [u_split]
    split_ifs with hi1 hi2
    · rw [(hdiv_props ⟨i, hi1⟩).2.2 z' k' β' ν', ite_eq_right (fun h0 => Nat.ne_of_gt hz' h0.1), sub_zero]
      have h0 := hu_zfree i hi1.1 z' (Nat.ne_of_gt hz') (val β', k') (E ν')
      rw [hcoeff_at z' (u i) β' k' ν'] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hsgn_ne ν')
    · rw [← (hnondiv_split ⟨i, hi2⟩).1]
      have h0 := hu_zfree i hi2.1 z' (Nat.ne_of_gt hz') (val β', k') (E ν')
      rw [hcoeff_at z' (u i) β' k' ν'] at h0
      exact (mul_eq_zero.mp h0).resolve_left (hsgn_ne ν')
    · simp
  have hu_split_coeff0 : ∀ (i : Fin (L + 1)), i ≠ 0 → ∀ (l' : Λ × ℤ) (m' : J →₀ ℕ),
      coeff 0 (u_split i) l' m' = bas.repr (τ l' m') i := by
    intro i hi l' m'
    rw [hτ i hi l' m']
    rcases l' with ⟨l1, k'⟩
    by_cases hlr : l1 ∈ Set.range val
    · rcases hlr with ⟨β', rfl⟩
      by_cases hm' : ∀ j, Odd (db (enum j)) → m' j ≤ 1
      · obtain ⟨ν', rfl⟩ := hEsurj m' hm'
        dsimp only [u_split]
        by_cases hdeg2 : (deg i : ℤ) = 2
        · have hi1 : i ≠ 0 ∧ (deg i : ℤ) = 2 := ⟨hi, hdeg2⟩
          rw [dite_eq_left hi1, hcoeff_at 0 (v ⟨i, hi1⟩) β' k' ν',
            (hdiv_props ⟨i, hi1⟩).2.2 0 k' β' ν', mul_sub,
            ← hcoeff_at 0 (u i) β' k' ν']
          congr 1
          have hd2 : deg i = 2 := by exact_mod_cast hdeg2
          by_cases hz : (val β', k') = 0 ∧ E ν' = 0
          · have hβ0 : β' = 0 := hval (by rw [hval0]; exact congrArg Prod.fst hz.1)
            have hk0 : k' = 0 := congrArg Prod.snd hz.1
            have hν0 : ν' = (0, ∅) := hEinj (hz.2.trans hE0.symm)
            rw [ite_eq_left ⟨rfl, hk0, hβ0, hν0⟩, ite_eq_left ⟨hd2, hz.1, hz.2⟩,
              hν0, hsgn0, Int.cast_one, one_mul, hh_eq_coeff ⟨i, hi1⟩]
          · have hnot : ¬ (0 = 0 ∧ k' = 0 ∧ β' = 0 ∧ ν' = (0, ∅)) := by
              rintro ⟨_, hk0, hβ0, hν0⟩
              apply hz
              exact ⟨Prod.ext (by rw [hβ0, hval0]; rfl) hk0, by rw [hν0, hE0]⟩
            rw [ite_eq_right hnot, mul_zero, ite_eq_right (fun h0 => hz ⟨h0.2.1, h0.2.2⟩)]
        · have hi2 : i ≠ 0 ∧ (deg i : ℤ) ≠ 2 := ⟨hi, hdeg2⟩
          rw [dite_eq_right (fun h => hdeg2 h.2), dite_eq_left hi2, ← (hnondiv_split ⟨i, hi2⟩).1]
          have hd2 : deg i ≠ 2 := fun h => hdeg2 (by exact_mod_cast h)
          simp [hd2]
      · push Not at hm'
        have hgt : ∃ j, Odd (db (enum j)) ∧ 1 < m' j := by
          obtain ⟨j, hj, hgt⟩ := hm'; exact ⟨j, hj, hgt⟩
        have hc0 : ∀ w : A, coeff 0 w (val β', k') m' = 0 := fun w => by
          dsimp only [coeff]; rw [dite_eq_left ⟨β', rfl⟩, ite_eq_left hgt]
        have hm'ne : m' ≠ 0 := by
          obtain ⟨j, _, hgt⟩ := hgt
          intro h0; rw [h0] at hgt; simp at hgt
        rw [hc0, hc0, ite_eq_right (fun h0 => hm'ne h0.2.2), sub_zero]
    · rw [hcoeff_out 0 _ (l1, k') m' hlr, hcoeff_out 0 _ (l1, k') m' hlr]
      have hl'ne : (l1, k') ≠ 0 := fun h0 => hlr ⟨0, by rw [hval0]; exact (congrArg Prod.fst h0).symm⟩
      rw [ite_eq_right (fun h0 => hl'ne h0.2.1), sub_zero]
  have hu_split_par : ∀ i : Fin (L + 1), u_split i ∈ 𝒜 ((deg i : ℤ) : ZMod 2) := by
    intro i
    dsimp only [u_split]
    split_ifs with hi1 hi2
    · have h0 : ((deg i : ℤ) : ZMod 2) = 0 := by rw [hi1.2]; decide
      rw [h0]
      exact hgr_par 0 0 _ (hdiv_split ⟨i, hi1⟩).2
    · exact hgr_par _ _ _ (hnondiv_split ⟨i, hi2⟩).2
    · exact Submodule.zero_mem _
  have hu_split_super : ∀ i j : Fin (L + 1),
      u_split i * u_split j =
        superSwapSign (fun r : Fin (L + 1) => (deg r : ℤ)) i j • (u_split j * u_split i) := by
    intro i j
    rw [hsuper _ _ _ _ (hu_split_par i) (hu_split_par j), superSwapSign_def]
    have hpar_eq : ∀ r : Fin (L + 1),
        (((deg r : ℤ) : ZMod 2) = 1 ↔ Odd (deg r)) ∧
        (((deg r : ℤ) : ZMod 2) = 0 ↔ ¬ Odd (deg r)) := by
      intro r
      have h1 : ((deg r : ℤ) : ZMod 2) = ((deg r : ℕ) : ZMod 2) := Int.cast_natCast _
      rw [h1, ZMod.natCast_eq_one_iff_odd, ZMod.natCast_eq_zero_iff_even, Nat.not_odd_iff_even]
      exact ⟨Iff.rfl, Iff.rfl⟩
    have h2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases h2 ((deg i : ℤ) : ZMod 2) with hi0 | hi1 <;>
    rcases h2 ((deg j : ℤ) : ZMod 2) with hj0 | hj1
    · have hni : ¬ Odd (deg i : ℤ) := by rw [Int.odd_natCast]; exact (hpar_eq i).2.mp hi0
      rw [hi0, hj0]; simp [hni]
    · have hni : ¬ Odd (deg i : ℤ) := by rw [Int.odd_natCast]; exact (hpar_eq i).2.mp hi0
      rw [hi0, hj1]; simp [hni]
    · have hnj : ¬ Odd (deg j : ℤ) := by rw [Int.odd_natCast]; exact (hpar_eq j).2.mp hj0
      rw [hi1, hj0]; simp [hnj]
    · have hoi : Odd (deg i : ℤ) := by rw [Int.odd_natCast]; exact (hpar_eq i).1.mp hi1
      have hoj : Odd (deg j : ℤ) := by rw [Int.odd_natCast]; exact (hpar_eq j).1.mp hj1
      rw [hi1, hj1]; simp [hoi, hoj, ZMod.val_one]
  -- `c_Y d` is `z`-free and lies in `𝒜 0`
  have hcY_zfree : ∀ d z', 0 < z' → ∀ k' β' ν',
      laur.presentation.coefficient z' k' (coneBulkCoefficient data β' ν' (e (c_Y (Multiplicative.ofAdd d)))) = 0 := by
    intro d z' hz' k' β' ν'
    have h0 := hexp d z' (val β', k') (E ν')
    rw [hcoeff_at z' _ β' k' ν', ite_eq_right (fun hc => Nat.ne_of_gt hz' hc.1)] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hsgn_ne ν')
  have hcY_par : ∀ d : effectiveNumericalCurveClasses Y.structureMap,
      c_Y (Multiplicative.ofAdd d) ∈ 𝒜 0 := by
    intro d
    let c₀ := ((DirectSum.decompose 𝒜 (c_Y (Multiplicative.ofAdd d)) 0 : 𝒜 0) : A)
    let c₁ := ((DirectSum.decompose 𝒜 (c_Y (Multiplicative.ofAdd d)) 1 : 𝒜 1) : A)
    have hsum_c : c_Y (Multiplicative.ofAdd d) = c₀ + c₁ := by
      have h1 := (DirectSum.sum_support_decompose 𝒜 (c_Y (Multiplicative.ofAdd d))).symm
      refine h1.trans ((Finset.sum_subset (Finset.subset_univ _) fun p _ hp => by
        rw [DFinsupp.notMem_support_iff.mp hp, ZeroMemClass.coe_zero]).trans ?_)
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    have hc1_zero : c₁ = 0 := by
      refine e.injective ((coneBulkCoefficient_separation data _ fun β' ν' => ?_).trans (map_zero e).symm)
      by_cases hcard : ((ν'.2.card : ℕ) : ZMod 2) = 1
      · apply laur.presentation.eq_zero_of_coefficient
        intro z' k'
        have htot : coneBulkCoefficient data β' ν' (e (c_Y (Multiplicative.ofAdd d))) = 0 := by
          apply laur.presentation.eq_zero_of_coefficient
          intro z'' k''
          have h0 := hexp d z'' (val β', k'') (E ν')
          have hEne : E ν' ≠ 0 := by
            intro hE0'
            have hν0 : ν' = (0, ∅) := hEinj (hE0'.trans hE0.symm)
            rw [hν0] at hcard; simp at hcard
          rw [hcoeff_at z'' _ β' k'' ν', ite_eq_right (fun hc => hEne hc.2.2)] at h0
          exact (mul_eq_zero.mp h0).resolve_left (hsgn_ne ν')
        have hc0_0 : coneBulkCoefficient data β' ν' (e c₀) = 0 :=
          coneBulkCoefficient_eq_zero_of_mem_parity data e grading 𝒜 F hstruct
            (SetLike.coe_mem _) β' ν' (by rw [hcard]; decide)
        rw [hsum_c, map_add, map_add, hc0_0, zero_add] at htot
        rw [htot, map_zero]
      · exact coneBulkCoefficient_eq_zero_of_mem_parity data e grading 𝒜 F hstruct
          (SetLike.coe_mem _) β' ν' hcard
    rw [hsum_c, hc1_zero, add_zero]
    exact SetLike.coe_mem _
  -- Parity of `superMonomial u_split P₁`
  let oddDeg : Fin (L + 1) → ℤ := fun r => if decide (deg r % 2 = 1) then 1 else 0
  have hoddDeg_iff : ∀ r : Fin (L + 1), Odd (oddDeg r) ↔ deg r % 2 = 1 := fun r => by
    dsimp only [oddDeg]
    by_cases hmod : deg r % 2 = 1 <;> simp [hmod]
  have hsuperMon_par : ∀ P₁ : Fin (L + 1) →₀ ℕ,
      superMonomial u_split P₁ ∈ 𝒜 ((bulkOddExp oddDeg P₁ : ℕ) : ZMod 2) := by
    intro P₁
    induction P₁ using superMonomial_induction with
    | h0 =>
      rw [superMonomial_zero, bulkOddExp_def, Finsupp.sum_zero_index, Nat.cast_zero]
      exact SetLike.GradedOne.one_mem
    | h1 P r hr ih =>
      rw [superMonomial_add_single_of_le u_split P r hr]
      have hodd_add : ((bulkOddExp oddDeg (P + Finsupp.single r 1) : ℕ) : ZMod 2) =
          ((deg r : ℤ) : ZMod 2) + ((bulkOddExp oddDeg P : ℕ) : ZMod 2) := by
        rw [bulkOddExp_def, bulkOddExp_def,
          Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> ring),
          Finsupp.sum_single_index (by simp)]
        push_cast
        have hr_eq : (if Odd (oddDeg r) then (1 : ZMod 2) else 0) =
            ((deg r : ℕ) : ZMod 2) := by
          by_cases hmod : deg r % 2 = 1
          · have hodd : Odd (oddDeg r) := (hoddDeg_iff r).mpr hmod
            rw [ite_eq_left hodd, ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr hmod)]
          · have hne : ¬ Odd (oddDeg r) := fun h => hmod ((hoddDeg_iff r).mp h)
            rw [ite_eq_right hne, ZMod.natCast_eq_zero_iff_even.mpr (Nat.even_iff.mpr (by omega))]
        rw [hr_eq, add_comm]
      rw [hodd_add]
      exact SetLike.GradedMul.mul_mem (hu_split_par r) ih
  have hfinsupp_sum_apply : ∀ {α ι' M' : Type} [AddCommMonoid M']
      (s : Finset α) (f : α → ι' →₀ M') (r : ι'), (∑ a ∈ s, f a) r = ∑ a ∈ s, f a r :=
    fun s f r => map_sum (Finsupp.applyAddHom r) f s
  -- `x` is `z`-free on each coordinate `bA.repr x i`
  have hx_coord_zfree : ∀ (i : Fin (L + 1)) (z' : ℕ), 0 < z' → ∀ (k' : ℤ) (β' : M) (ν' : BulkIndex[db]),
      laur.presentation.coefficient z' k' (coneBulkCoefficient data β' ν' (e (bA.repr x i))) = 0 := by
    intro i z' hz' k' β' ν'
    have h0 := congrArg (fun v => bas.repr v i) (hx_zfree z' (val β', k') (E ν') (Nat.ne_of_gt hz'))
    dsimp only [fam] at h0
    rw [map_sum, hfinsupp_sum_apply, map_zero, Finsupp.zero_apply] at h0
    simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
    rw [hcoeff_at z' _ β' k' ν'] at h0
    exact (mul_eq_zero.mp h0).resolve_left (hsgn_ne ν')
  -- Decompose `bA.repr y j` by parity: `y_part j s ∈ 𝒜 s`
  let y_part : Fin (L + 1) → ZMod 2 → A := fun j s =>
    ((DirectSum.decompose 𝒜 (bA.repr y j) s : 𝒜 s) : A)
  have hy_decomp : ∀ j : Fin (L + 1), bA.repr y j = ∑ s : ZMod 2, y_part j s := fun j => by
    refine (DirectSum.sum_support_decompose 𝒜 (bA.repr y j)).symm.trans
      (Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_)
    dsimp only [y_part]
    rw [DFinsupp.notMem_support_iff.mp hs, ZeroMemClass.coe_zero]
  -- Helper: parity of `bulkOddExp θ (E ν')` equals `((ν'.2.card : ℕ) : ZMod 2)`
  have hbulkOdd_E : ∀ ν' : BulkIndex[db],
      ((bulkOddExp θ (E ν') : ℕ) : ZMod 2) = ((ν'.2.card : ℕ) : ZMod 2) := by
    intro ν'
    rw [bulkOddExp_def]
    have hsum : (E ν').sum (fun j c => if Odd (θ j) then c else 0) = ν'.2.card := by
      rw [Finsupp.sum]
      calc ∑ j ∈ (E ν').support, (if Odd (θ j) then (E ν') j else 0)
          = ∑ j ∈ (E ν').support.filter (fun j => Odd (θ j)), (E ν') j := by
              rw [Finset.sum_filter]
        _ = ∑ _j ∈ (E ν').support.filter (fun j => Odd (θ j)), (1 : ℕ) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj1 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hj).1
              have hjodd := (hθodd j).mp (Finset.mem_filter.mp hj).2
              have hval_j := enumerationExponent_apply_odd db enum.symm ν' ⟨enum j, hjodd⟩
              simp only [Equiv.symm_apply_apply] at hval_j
              rw [hval_j] at hj1 ⊢
              split_ifs at hj1 ⊢ <;> omega
        _ = ((E ν').support.filter (fun j => Odd (θ j))).card := by simp
        _ = ν'.2.card := by
              symm
              refine Finset.card_bij (fun a _ => enum.symm a.val) ?_ ?_ ?_
              · intro a ha
                refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr ?_, ?_⟩
                · rw [enumerationExponent_apply_odd db enum.symm ν' a, ite_eq_left ha]; omega
                · exact (hθodd _).mpr (by simpa using a.2)
              · intro a₁ _ a₂ _ h; exact Subtype.ext (enum.symm.injective h)
              · intro j hj
                have hj1 := Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hj).1
                have hjodd := (hθodd j).mp (Finset.mem_filter.mp hj).2
                have hmem : ⟨enum j, hjodd⟩ ∈ ν'.2 := by
                  have hval_j := enumerationExponent_apply_odd db enum.symm ν' ⟨enum j, hjodd⟩
                  simp only [Equiv.symm_apply_apply] at hval_j
                  rw [hval_j] at hj1
                  by_contra hnot; rw [ite_eq_right hnot] at hj1; exact hj1 rfl
                exact ⟨⟨enum j, hjodd⟩, hmem, by simp⟩
    rw [hsum]
  -- Helper: for any `w ∈ 𝒜 p`, `coeff n' w l' m' ≠ 0 → (bulkOddExp θ m' : ZMod 2) = p`
  have hcoeff_par : ∀ {p : ZMod 2} {w : A}, w ∈ 𝒜 p → ∀ n' l' m',
      coeff n' w l' m' ≠ 0 → ((bulkOddExp θ m' : ℕ) : ZMod 2) = p := by
    intro p w hw n' l' m' hne
    by_cases hlr : l'.1 ∈ Set.range val
    · rcases hlr with ⟨β', hβ'⟩
      have hl'eq : l' = (val β', l'.2) := Prod.ext hβ'.symm rfl
      rw [hl'eq] at hne
      by_cases hm' : ∀ j, Odd (db (enum j)) → m' j ≤ 1
      · obtain ⟨ν', rfl⟩ := hEsurj m' hm'
        rw [hbulkOdd_E ν']
        by_contra hneq
        have h0 := coneBulkCoefficient_eq_zero_of_mem_parity data e grading 𝒜 F hstruct
          hw β' ν' hneq
        rw [hcoeff_at n' w β' l'.2 ν', h0, map_zero, mul_zero] at hne
        exact hne rfl
      · push Not at hm'
        have hgt : ∃ j, Odd (db (enum j)) ∧ 1 < m' j := by
          obtain ⟨j, hj, hgt⟩ := hm'; exact ⟨j, hj, hgt⟩
        dsimp only [coeff] at hne
        rw [dite_eq_left ⟨β', rfl⟩, ite_eq_left hgt] at hne
        exact absurd rfl hne
    · exact absurd (hcoeff_out n' w l' m' hlr) hne
  -- Helper: `M`-boundedness of `coeff n' w` (uniform in `n'`!)
  have hcoeff_Mbd : ∀ w : A, ∀ (β' : M) (m' : J →₀ ℕ), ∃ b : ℤ, ∀ k' < b, ∀ n' : ℕ,
      coeff n' w (val β', k') m' = 0 := by
    intro w β' m'
    by_cases hm' : ∀ j, Odd (db (enum j)) → m' j ≤ 1
    · obtain ⟨ν', rfl⟩ := hEsurj m' hm'
      obtain ⟨b, hb⟩ := hbd (coneBulkCoefficient data β' ν' (e w))
      refine ⟨b, fun k' hk' n' => ?_⟩
      rw [hcoeff_at n' w β' k' ν', hb k' hk' n', mul_zero]
    · push Not at hm'
      have hgt : ∃ j, Odd (db (enum j)) ∧ 1 < m' j := by
        obtain ⟨j, hj, hgt⟩ := hm'; exact ⟨j, hj, hgt⟩
      refine ⟨0, fun k' _ n' => ?_⟩
      dsimp only [coeff]
      rw [dite_eq_left ⟨β', rfl⟩, ite_eq_left hgt]
  -- Apply `curve_block_degree_bound` for each `(i, j)` and take max to get global `(R_max, K_max)`
  have hbound_ij : ∀ i j : Fin (L + 1), ∃ (R_ij : ℕ) (K_ij : ℤ),
      ∀ (βd : M) (kd : ℤ) (n' : ℕ) (ψ φ' : (Λ × ℤ) × (J →₀ ℕ))
        (P₁ : Fin (L + 1) →₀ ℕ) (Λ₁ : List ((Λ × ℤ) × (J →₀ ℕ))),
        P₁ 0 = 0 →
        (∀ r, Odd (deg r) → P₁ r ≤ 1) →
        (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
        ((val βd, kd), 0) + ψ + φ' + Λ₁.sum = ((val β, k), E ν) →
        coeff n' (bA.repr y j) ψ.1 ψ.2 ≠ 0 →
        coeff 0 (bA.repr x i) φ'.1 φ'.2 ≠ 0 →
        ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => coeff 0 (u_split p.2) p.1.1 p.1.2).prod ≠ 0 →
        wt βd ≤ wt β ∧
          (P₁.sum fun r c => if r ≠ 0 ∧ deg r = 2 then c else 0) ≤ R_ij ∧
          kd ≤ K_ij := by
    intro i j
    refine curve_block_degree_bound hdu laur data hwt_pos hwt_fin e grading 𝒜 F hstruct
      val hval hvadd enum E (fun _ => rfl) (0 : Fin (L + 1)) deg
      (fun r hr => quantumBasis_degree_ne_zero Y φ deg hφ hunit r hr)
      u_split
      (fun r hr hdeg2 => by
        have h1 : r ≠ 0 ∧ (deg r : ℤ) = 2 := ⟨hr, by exact_mod_cast hdeg2⟩
        dsimp only [u_split]; rw [dite_eq_left h1]; exact (hdiv_props ⟨r, h1⟩).1)
      (fun r hr hdeg2 => by
        have h2 : r ≠ 0 ∧ (deg r : ℤ) ≠ 2 := ⟨hr, by intro h; apply hdeg2; exact_mod_cast h⟩
        dsimp only [u_split]; rw [dite_eq_right (fun h => h2.2 h.2), dite_eq_left h2]
        exact (hnondiv_split ⟨r, h2⟩).2)
      (fun p => coeff 0 (bA.repr x i) p.1 p.2)
      (fun l' k' m' hl => hcoeff_out 0 _ (l', k') m' hl)
      (fun β' m' => by
        obtain ⟨b, hb⟩ := hcoeff_Mbd (bA.repr x i) β' m'
        exact ⟨b, fun k' hk' => hb k' hk' 0⟩)
      (fun n' p => coeff n' (bA.repr y j) p.1 p.2)
      (fun n' l' k' m' hl => hcoeff_out n' _ (l', k') m' hl)
      (fun β' m' => hcoeff_Mbd (bA.repr y j) β' m')
      (fun r p => coeff 0 (u_split r) p.1 p.2)
      (fun r l' k' m' hl => hcoeff_out 0 _ (l', k') m' hl)
      (fun r β' m' => by
        obtain ⟨b, hb⟩ := hcoeff_Mbd (u_split r) β' m'
        exact ⟨b, fun k' hk' => hb k' hk' 0⟩)
      (fun r k' _ hne => by
        rw [← hE0, hcoeff_at 0 (u_split r) 0 k' (0, ∅), hsgn0, Int.cast_one, one_mul] at hne
        exact hne)
      β k ν
  choose Rij Kij hRKij using hbound_ij
  let R_max : ℕ := Finset.univ.sup fun p : Fin (L + 1) × Fin (L + 1) => Rij p.1 p.2
  let K_max : ℤ := (Finset.univ.image fun p : Fin (L + 1) × Fin (L + 1) => Kij p.1 p.2).max'
    (Finset.image_nonempty.mpr ⟨(0, 0), Finset.mem_univ _⟩)
  have hR_le : ∀ i j, Rij i j ≤ R_max := fun i j =>
    Finset.le_sup (f := fun p : Fin (L + 1) × Fin (L + 1) => Rij p.1 p.2) (Finset.mem_univ (i, j))
  have hK_le : ∀ i j, Kij i j ≤ K_max := fun i j =>
    Finset.le_max' (Finset.univ.image fun p : Fin (L + 1) × Fin (L + 1) => Kij p.1 p.2) (Kij i j)
      (Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩)
  -- Same bound works with `y_part j s` in place of `bA.repr y j` (since `coeff n' (y_part j s) ≠ 0 → coeff n' (bA.repr y j) ≠ 0`)
  have hy_part_eq_ite : ∀ (j : Fin (L + 1)) (s : ZMod 2) (n' : ℕ) (p : (Λ × ℤ) × (J →₀ ℕ)),
      coeff n' (y_part j s) p.1 p.2 =
        if ((bulkOddExp θ p.2 : ℕ) : ZMod 2) = s then coeff n' (bA.repr y j) p.1 p.2 else 0 := by
    intro j s n' p
    by_cases hp : ((bulkOddExp θ p.2 : ℕ) : ZMod 2) = s
    · rw [ite_eq_left hp]
      conv_rhs => rw [hy_decomp j, hcoeff_sum]
      symm
      refine Finset.sum_eq_single s (fun s' _ hs' => ?_) (fun h => absurd (Finset.mem_univ s) h)
      by_contra hne
      exact hs' ((hcoeff_par (SetLike.coe_mem _) n' p.1 p.2 hne).symm.trans hp)
    · rw [ite_eq_right hp]
      by_contra hne
      exact hp (hcoeff_par (SetLike.coe_mem _) n' p.1 p.2 hne)
  -- Finite set of active curve classes `S_d`
  obtain ⟨S_d, hSd_mem⟩ := hSd
  -- Helper: `P₁` splits uniquely into `(P_red, Q)` when `P₁ 0 = 0`
  let extRed : (J_sub → ℕ) → (Fin (L + 1) →₀ ℕ) := fun P_red =>
    Finsupp.equivFunOnFinite.symm fun r => if hr : r ≠ 0 ∧ (deg r : ℤ) ≠ 2 then P_red ⟨r, hr⟩ else 0
  let resRed : (Fin (L + 1) →₀ ℕ) → (J_sub → ℕ) := fun P₁ r => P₁ r.1
  let resDiv : (Fin (L + 1) →₀ ℕ) → (Fin (L + 1) →₀ ℕ) := fun P₁ =>
    Finsupp.equivFunOnFinite.symm fun r => if r ≠ 0 ∧ (deg r : ℤ) = 2 then P₁ r else 0
  have hP1_split : ∀ P₁ : Fin (L + 1) →₀ ℕ, P₁ 0 = 0 → extRed (resRed P₁) + resDiv P₁ = P₁ := by
    intro P₁ hP0
    ext r
    simp only [Finsupp.add_apply, extRed, resRed, resDiv,
      Finsupp.equivFunOnFinite_symm_apply_apply]
    by_cases hr0 : r = 0
    · subst hr0; simp [hP0]
    · by_cases hr2 : (deg r : ℤ) = 2 <;> simp [hr0, hr2]
  have hQ_sum : ∀ (Q : Fin (L + 1) →₀ ℕ) (r : ℕ), Q ∈ D_fin.finsuppAntidiag r →
      (∀ t, (extRed (resRed Q)) t = 0) ∧
      (∀ P_red : J_sub → ℕ, resRed (extRed P_red + Q) = P_red ∧ resDiv (extRed P_red + Q) = Q) ∧
      (Q.sum fun t c => if t ≠ 0 ∧ deg t = 2 then c else 0) = r := by
    intro Q r hQ
    obtain ⟨hsumQ, hsuppQ⟩ := Finset.mem_finsuppAntidiag'.mp hQ
    have hQ_out : ∀ t : Fin (L + 1), ¬ (t ≠ 0 ∧ (deg t : ℤ) = 2) → Q t = 0 := by
      intro t ht
      by_contra hne
      have hmem := hsuppQ (Finsupp.mem_support_iff.mpr hne)
      exact ht (Finset.mem_filter.mp hmem).2
    refine ⟨fun t => ?_, fun P_red => ⟨?_, ?_⟩, ?_⟩
    · simp only [extRed, resRed, Finsupp.equivFunOnFinite_symm_apply_apply]
      split_ifs with ht
      · exact hQ_out t (fun h => ht.2 h.2)
      · rfl
    · funext t
      simp only [resRed, Finsupp.add_apply, extRed, Finsupp.equivFunOnFinite_symm_apply_apply,
        dite_eq_left t.2]
      rw [hQ_out t.1 (fun h => t.2.2 h.2), add_zero]
    · ext t
      simp only [resDiv, Finsupp.add_apply, extRed, Finsupp.equivFunOnFinite_symm_apply_apply]
      by_cases ht : t ≠ 0 ∧ (deg t : ℤ) = 2
      · rw [ite_eq_left ht, dite_eq_right (fun h => h.2 ht.2), zero_add]
      · rw [ite_eq_right ht, hQ_out t ht]
    · rw [← hsumQ, Finsupp.sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htf := (Finset.mem_filter.mp (hsuppQ ht)).2
      have hd2 : deg t = 2 := by exact_mod_cast htf.2
      simp [htf.1, hd2]
  -- Core single-monomial evaluation identity (from `single_monomial_eval_general`)!
  have hsingle_eval : ∀ (i j : Fin (L + 1)) (s : ZMod 2)
      (d : effectiveNumericalCurveClasses Y.structureMap) (P₁ : Fin (L + 1) →₀ ℕ),
      P₁ 0 = 0 →
      (Function.support fun q : ((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ)) =>
        if (exponent d, 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), E ν) ∧
            (P₁.toMultiset.sort (· ≤ ·)).length = q.2.2.length then
          bulkStarFamilySign θ t deg q.1 q.2.1 q.2.2 P₁ *
            ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => bas.repr (τ p.1.1 p.1.2) p.2).prod *
            coeff 0 (bA.repr x i) q.2.1.1 q.2.1.2 *
            coeff n (y_part j s) q.1.1 q.1.2
        else 0).Finite ∧
      coeff n ((((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val)) * (bA.repr x i * y_part j s)) *
          (c_Y (Multiplicative.ofAdd d) * superMonomial u_split P₁)) (val β, k) (E ν) =
        ∑ᶠ q : ((Λ × ℤ) × (J →₀ ℕ)) × ((Λ × ℤ) × (J →₀ ℕ)) × List ((Λ × ℤ) × (J →₀ ℕ)),
          if (exponent d, 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), E ν) ∧
              (P₁.toMultiset.sort (· ≤ ·)).length = q.2.2.length then
            bulkStarFamilySign θ t deg q.1 q.2.1 q.2.2 P₁ *
              ((q.2.2.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => bas.repr (τ p.1.1 p.1.2) p.2).prod *
              coeff 0 (bA.repr x i) q.2.1.1 q.2.1.2 *
              coeff n (y_part j s) q.1.1 q.1.2
          else 0 := by
    intro i j s d P₁ hP0
    obtain ⟨βd, hβd⟩ := hexp_rng d
    have hed_eq : exponent d = (val βd, (exponent d).2) := Prod.ext hβd.symm rfl
    rw [hed_eq]
    exact single_monomial_eval_general hdu laur data e 𝒜 hsuper val hval hvadd enum
      E (fun _ => rfl) sgn (fun _ => rfl) coeff hcoeff_at hcoeff_out hcoeff_smul hcoeff_Mbd
      (fun hw => hcoeff_par hw) deg t i s (bA.repr x i) (y_part j s)
      (c_Y (Multiplicative.ofAdd d)) u_split (fun r l' m' => bas.repr (τ l' m') r)
      (hx_par i) (SetLike.coe_mem _) (hcY_par d) hu_split_par
      (hcY_zfree d) (hx_coord_zfree i) hu_split_zfree hu_split_coeff0
      βd (exponent d).2 (fun n' l' m' => by rw [← hed_eq]; exact hexp d n' l' m')
      P₁ hP0 β k ν n
  -- Expand LHS: `fam (star x y) n (val β, k) (E ν)`!
  -- First, `fam (c • (1 ⊗ₜ w)) n l' m' = coeff n c l' m' • eCoh w`
  have hfam_tmul : ∀ (c : A) (w : Hℂ[Y]),
      fam (c • (1 ⊗ₜ[ℂ] w)) n (val β, k) (E ν) = coeff n c (val β, k) (E ν) • eCoh w := by
    intro c w
    have hw : c • (1 ⊗ₜ[ℂ] w) = ∑ r : Fin (L + 1),
        (((quantumPoincareBasis Y φ).1.repr w r) • c) • bA r := by
      conv_lhs => rw [← (quantumPoincareBasis Y φ).1.sum_repr w]
      rw [TensorProduct.tmul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [TensorProduct.tmul_smul, smul_comm, ← Algebra.TensorProduct.basis_apply]
      change (((quantumPoincareBasis Y φ).1.repr w r) • (c • bA r)) = _
      rw [smul_assoc]
    dsimp only [fam]
    have hrepr : ∀ r : Fin (L + 1),
        bA.repr (c • (1 ⊗ₜ[ℂ] w)) r = ((quantumPoincareBasis Y φ).1.repr w r) • c := by
      intro r
      rw [hw, map_sum, hfinsupp_sum_apply]
      simp only [map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    calc ∑ r, coeff n (bA.repr (c • (1 ⊗ₜ[ℂ] w)) r) (val β, k) (E ν) • bas r
        = ∑ r, (((quantumPoincareBasis Y φ).1.repr w r) * coeff n c (val β, k) (E ν)) • bas r :=
            Finset.sum_congr rfl fun r _ => by rw [hrepr r, hcoeff_smul]
      _ = coeff n c (val β, k) (E ν) • ∑ r, ((quantumPoincareBasis Y φ).1.repr w r) • bas r := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun r _ => by rw [smul_smul, mul_comm]
      _ = coeff n c (val β, k) (E ν) • eCoh w := by
            congr 1
            have h1 := congrArg eCoh ((quantumPoincareBasis Y φ).1.sum_repr w)
            rw [map_sum] at h1
            refine (Finset.sum_congr rfl fun r _ => ?_).trans h1
            rw [map_smul]; rfl
  -- Next, expand `star x y` as a finite sum over `i, j, s, k'`!
  have hstar_expand : fam (star x y) n (val β, k) (E ν) =
      ∑ i : Fin (L + 1), ∑ j : Fin (L + 1), ∑ s : ZMod 2, ∑ k' : Fin (L + 1),
        coeff n ((((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val)) * (bA.repr x i * y_part j s)) *
            c_eval i j k') (val β, k) (E ν) • eCoh ((quantumPoincareBasis Y φ).2.1 k') := by
    have hx_sum : x = ∑ i : Fin (L + 1), bA.repr x i ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 i := by
      conv_lhs => rw [← bA.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.TensorProduct.basis_apply]
      change (bA.repr x i * 1) ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 i = _
      rw [mul_one]
    have hy_sum : y = ∑ j : Fin (L + 1), ∑ s : ZMod 2,
        y_part j s ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 j := by
      conv_lhs => rw [← bA.sum_repr y]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.TensorProduct.basis_apply, hy_decomp j]
      change ((∑ s : ZMod 2, y_part j s) * 1) ⊗ₜ[ℂ] (quantumPoincareBasis Y φ).1 j = _
      rw [mul_one, TensorProduct.sum_tmul]
    have hfam_sum : ∀ {α : Type} (S : Finset α) (f : α → A ⊗[ℂ] Hℂ[Y]),
        fam (∑ a ∈ S, f a) n (val β, k) (E ν) = ∑ a ∈ S, fam (f a) n (val β, k) (E ν) := by
      intro α S f
      dsimp only [fam]
      calc ∑ r, coeff n (bA.repr (∑ a ∈ S, f a) r) (val β, k) (E ν) • bas r
          = ∑ r, (∑ a ∈ S, coeff n (bA.repr (f a) r) (val β, k) (E ν)) • bas r := by
              refine Finset.sum_congr rfl fun r _ => ?_
              rw [map_sum, hfinsupp_sum_apply, hcoeff_sum]
        _ = ∑ a ∈ S, ∑ r, coeff n (bA.repr (f a) r) (val β, k) (E ν) • bas r := by
              simp_rw [Finset.sum_smul]
              exact Finset.sum_comm
    conv_lhs => rw [hx_sum, map_sum, AddMonoidHom.finsetSum_apply, hfam_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hy_sum, map_sum, hfam_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, hfam_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hstar_tmul _ s _ _ _ _ _ _ (hx_par i) (SetLike.coe_mem _) (hφ_mem i) (hφ_mem j),
      hstar_unit i j, Finset.smul_sum, hfam_sum]
    refine Finset.sum_congr rfl fun k' _ => ?_
    rw [smul_smul, hfam_tmul]
  -- Finite set of active `(d, P_red)` for `(i, j, k')`
  let S_red : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) →
      effectiveNumericalCurveClasses Y.structureMap → Finset (J_sub → ℕ) :=
    fun i j k' d => (hred_fin i j k' (Multiplicative.ofAdd d)).toFinset
  -- For each `(i, j, k', s)`, expand `c_eval i j k'` using `ceval_coeff_expand_general`!
  have hceval_coeff : ∀ (i j k' : Fin (L + 1)) (s : ZMod 2),
      coeff n ((((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val)) * (bA.repr x i * y_part j s)) *
          c_eval i j k') (val β, k) (E ν) =
        ∑ d ∈ S_d, ∑ P_red ∈ S_red i j k' d,
          ∑ r ∈ Finset.range (R_max + 1), ∑ Q ∈ D_fin.finsuppAntidiag r,
            (character d *
              bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d (extRed P_red + Q)) *
              coeff n ((((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val)) * (bA.repr x i * y_part j s)) *
                (c_Y (Multiplicative.ofAdd d) * superMonomial u_split (extRed P_red + Q))) (val β, k) (E ν) := by
    intro i j k' s
    refine ceval_coeff_expand_general laur data e grading 𝒜 F hstruct val E sgn coeff hcoeff_at
      Y φ deg hφ pair c_Y a h v u' exp_v c_eval character hchar_eq u_split hu_split_super
      (fun r => by dsimp only [u_split]; rw [dite_eq_left r.2])
      (fun r => by dsimp only [u_split]; rw [dite_eq_right (fun h' => r.2.2 h'.2), dite_eq_left r.2])
      ha_def hdiv_eq hred_fin hfil_fin hfil_sum hexp_v i j k' β k ν n _ S_d R_max ?_
    intro d P_red r Q hQ ha_ne hout
    have hP1_0 : (extRed P_red + Q) 0 = 0 := by
      rw [Finsupp.add_apply]
      have h1 : extRed P_red 0 = 0 := by simp [extRed]
      have h2 : Q 0 = 0 := by
        by_contra hne
        have hm := (Finset.mem_finsuppAntidiag'.mp hQ).2 (Finsupp.mem_support_iff.mpr hne)
        exact (Finset.mem_filter.mp hm).2.1 rfl
      rw [h1, h2]
    have hP1_odd : ∀ t, Odd (deg t) → (extRed P_red + Q) t ≤ 1 := by
      intro t ht
      have ha_odd : ∀ t' : J_sub, Odd (deg t'.1) → P_red t' ≤ 1 := by
        rw [ha_def] at ha_ne
        by_contra hnot
        rw [ite_eq_right hnot] at ha_ne
        exact ha_ne rfl
      rw [Finsupp.add_apply]
      have hQ0 : Q t = 0 := by
        by_contra hne
        have hm := (Finset.mem_finsuppAntidiag'.mp hQ).2 (Finsupp.mem_support_iff.mpr hne)
        have h2 : deg t = 2 := by exact_mod_cast (Finset.mem_filter.mp hm).2.2
        rw [h2] at ht; exact absurd ht (by decide)
      rw [hQ0, add_zero]
      simp only [extRed, Finsupp.equivFunOnFinite_symm_apply_apply]
      split_ifs with hsub
      · exact ha_odd ⟨t, hsub⟩ ht
      · omega
    rw [(hsingle_eval i j s d (extRed P_red + Q) hP1_0).2]
    refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
    by_cases hcond : (exponent d, 0) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), E ν) ∧
        ((extRed P_red + Q).toMultiset.sort (· ≤ ·)).length = q.2.2.length
    · rw [ite_eq_left hcond]
      by_contra hne
      have hYne : coeff n (y_part j s) q.1.1 q.1.2 ≠ 0 := right_ne_zero_of_mul hne
      have hYne' : coeff n (bA.repr y j) q.1.1 q.1.2 ≠ 0 := by
        rw [hy_part_eq_ite] at hYne
        by_contra h0; rw [h0, ite_self] at hYne; exact hYne rfl
      have hXne : coeff 0 (bA.repr x i) q.2.1.1 q.2.1.2 ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul hne)
      have hτne : ((q.2.2.zip ((extRed P_red + Q).toMultiset.sort (· ≤ ·))).map
          fun w => bas.repr (τ w.1.1 w.1.2) w.2).prod ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
      have hUne : ((q.2.2.zip ((extRed P_red + Q).toMultiset.sort (· ≤ ·))).map
          fun w => coeff 0 (u_split w.2) w.1.1 w.1.2).prod ≠ 0 := by
        have hlist_eq : ((q.2.2.zip ((extRed P_red + Q).toMultiset.sort (· ≤ ·))).map
            fun w => coeff 0 (u_split w.2) w.1.1 w.1.2) =
            ((q.2.2.zip ((extRed P_red + Q).toMultiset.sort (· ≤ ·))).map
              fun w => bas.repr (τ w.1.1 w.1.2) w.2) := by
          apply List.ext_getElem (by simp)
          intro a' ha1 ha2
          have ha_zip : a' < (q.2.2.zip ((extRed P_red + Q).toMultiset.sort (· ≤ ·))).length := by
            simpa using ha1
          simp only [List.getElem_map]
          have hr0 : ((q.2.2.zip ((extRed P_red + Q).toMultiset.sort (· ≤ ·)))[a']'ha_zip).2 ≠ 0 := by
            have hmem : ((q.2.2.zip ((extRed P_red + Q).toMultiset.sort (· ≤ ·)))[a']'ha_zip).2 ∈
                (extRed P_red + Q).toMultiset.sort (· ≤ ·) :=
              (List.of_mem_zip (List.getElem_mem ha_zip)).2
            rw [Multiset.mem_sort, Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hmem
            intro h'; rw [h'] at hmem; exact hmem hP1_0
          exact hu_split_coeff0 _ hr0 _ _
        rw [hlist_eq]
        exact hτne
      obtain ⟨βd, hβd⟩ := hexp_rng d
      have hsum' : ((val βd, (exponent d).2), (0 : J →₀ ℕ)) + q.1 + q.2.1 + q.2.2.sum = ((val β, k), E ν) := by
        have heq : exponent d = (val βd, (exponent d).2) := Prod.ext hβd.symm rfl
        have h1 := hcond.1
        rwa [heq] at h1
      obtain ⟨_, hdiv_le, _⟩ := hRKij i j βd (exponent d).2 n q.1 q.2.1
        (extRed P_red + Q) q.2.2 hP1_0 hP1_odd hcond.2 hsum' hYne' hXne hUne
      rcases hout with hd_not | hr_gt
      · have ha0' : a i j k' (Multiplicative.ofAdd d) (fun r => (extRed P_red + Q) r.1) ≠ 0 := by
          have hres : (fun r : J_sub => (extRed P_red + Q) r.1) = P_red := ((hQ_sum Q r hQ).2.1 P_red).1
          rw [hres]
          exact ha_ne
        exact hd_not (hSd_mem d i j k' n q.1 q.2.1 (extRed P_red + Q) q.2.2
          hP1_0 hP1_odd hcond.2 hcond.1 ha0' hYne' hXne hτne)
      · have hdiv_eq_r : ((extRed P_red + Q).sum fun t c => if t ≠ 0 ∧ deg t = 2 then c else 0) = r := by
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> ring)]
          have h1 : ((extRed P_red).sum fun t c => if t ≠ 0 ∧ deg t = 2 then c else 0) = 0 := by
            rw [Finsupp.sum]
            refine Finset.sum_eq_zero fun t _ => ?_
            by_cases h : t ≠ 0 ∧ deg t = 2
            · rw [ite_eq_left h]
              simp only [extRed, Finsupp.equivFunOnFinite_symm_apply_apply]
              have h2 : (deg t : ℤ) = 2 := by exact_mod_cast h.2
              simp [h2]
            · rw [ite_eq_right h]
          rw [h1, zero_add]
          exact (hQ_sum Q r hQ).2.2
        rw [hdiv_eq_r] at hdiv_le
        have := le_trans hdiv_le (hR_le i j)
        omega
    · rw [ite_eq_right hcond]
  -- Assemble the full LHS into a finite sum over `(d, P₁, i, q)`!
  -- First define the unified finite set of `P₁` values:
  -- `S_P1 d := ⋃_{i, j, k', P_red ∈ S_red i j k' d, r ≤ R_max, Q ∈ D_fin.finsuppAntidiag r} {extRed P_red + Q}`
  let S_P1_red : effectiveNumericalCurveClasses Y.structureMap → Finset (J_sub → ℕ) := fun d =>
    Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => Finset.univ.biUnion fun k' =>
      S_red i j k' d
  let S_Q : Finset (Fin (L + 1) →₀ ℕ) :=
    (Finset.range (R_max + 1)).biUnion fun r => D_fin.finsuppAntidiag r
  let S_P1 : effectiveNumericalCurveClasses Y.structureMap → Finset (Fin (L + 1) →₀ ℕ) := fun d =>
    (S_P1_red d ×ˢ S_Q).image fun pq => extRed pq.1 + pq.2
  have hSP1_zero : ∀ d, ∀ P₁ ∈ S_P1 d, P₁ 0 = 0 := by
    intro d P₁ hP₁
    rcases Finset.mem_image.mp hP₁ with ⟨⟨P_red, Q⟩, hpq, rfl⟩
    obtain ⟨_, hQmem⟩ := Finset.mem_product.mp hpq
    rcases Finset.mem_biUnion.mp hQmem with ⟨r, _, hQr⟩
    rw [Finsupp.add_apply]
    have h1 : extRed P_red 0 = 0 := by simp [extRed]
    have h2 : Q 0 = 0 := by
      by_contra hne
      exact (Finset.mem_filter.mp ((Finset.mem_finsuppAntidiag'.mp hQr).2
        (Finsupp.mem_support_iff.mpr hne))).2.1 rfl
    rw [h1, h2]
  have hSP1_odd : ∀ d, ∀ P₁ ∈ S_P1 d, ∀ r, Odd (deg r) → P₁ r ≤ 1 := by
    intro d P₁ hP₁ t ht
    rcases Finset.mem_image.mp hP₁ with ⟨⟨P_red, Q⟩, hpq, rfl⟩
    obtain ⟨hPred, hQmem⟩ := Finset.mem_product.mp hpq
    rcases Finset.mem_biUnion.mp hQmem with ⟨r, _, hQr⟩
    rcases Finset.mem_biUnion.mp hPred with ⟨i, _, hi⟩
    rcases Finset.mem_biUnion.mp hi with ⟨j, _, hj⟩
    rcases Finset.mem_biUnion.mp hj with ⟨k', _, hk'⟩
    have ha_ne : a i j k' (Multiplicative.ofAdd d) P_red ≠ 0 := (Set.Finite.mem_toFinset _).mp hk'
    have ha_odd : ∀ t' : J_sub, Odd (deg t'.1) → P_red t' ≤ 1 := by
      rw [ha_def] at ha_ne
      by_contra hnot; rw [ite_eq_right hnot] at ha_ne; exact ha_ne rfl
    rw [Finsupp.add_apply]
    have hQ0 : Q t = 0 := by
      by_contra hne
      have h2 : deg t = 2 := by
        exact_mod_cast (Finset.mem_filter.mp ((Finset.mem_finsuppAntidiag'.mp hQr).2
          (Finsupp.mem_support_iff.mpr hne))).2.2
      rw [h2] at ht; exact absurd ht (by decide)
    rw [hQ0, add_zero]
    simp only [extRed, Finsupp.equivFunOnFinite_symm_apply_apply]
    split_ifs with hsub
    · exact ha_odd ⟨t, hsub⟩ ht
    · omega
  -- Helper: rewriting the inner `(P_red, r, Q)` sum into a sum over `P₁ ∈ S_P1 d`
  have hsum_P1_eq : ∀ (i j k' : Fin (L + 1)) (s : ZMod 2)
      (d : effectiveNumericalCurveClasses Y.structureMap),
      ∑ P_red ∈ S_red i j k' d, ∑ r ∈ Finset.range (R_max + 1), ∑ Q ∈ D_fin.finsuppAntidiag r,
        (character d * bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d (extRed P_red + Q)) *
          coeff n ((((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val)) * (bA.repr x i * y_part j s)) *
            (c_Y (Multiplicative.ofAdd d) * superMonomial u_split (extRed P_red + Q))) (val β, k) (E ν) =
      ∑ P₁ ∈ S_P1 d,
        (character d * bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d P₁) *
          coeff n ((((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val)) * (bA.repr x i * y_part j s)) *
            (c_Y (Multiplicative.ofAdd d) * superMonomial u_split P₁)) (val β, k) (E ν) := by
    intro i j k' s d
    -- First collapse `∑ r, ∑ Q` into `∑ Q ∈ S_Q` (disjoint antidiagonals)
    have hdisj_Q : Set.PairwiseDisjoint (Finset.range (R_max + 1) : Set ℕ)
        (fun r => D_fin.finsuppAntidiag r) := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro Q h1 h2
      have s1 := (Finset.mem_finsuppAntidiag'.mp h1).1
      have s2 := (Finset.mem_finsuppAntidiag'.mp h2).1
      exact hne (s1.symm.trans s2)
    have h1 : ∀ P_red, (∑ r ∈ Finset.range (R_max + 1), ∑ Q ∈ D_fin.finsuppAntidiag r,
        (character d * bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d (extRed P_red + Q)) *
          coeff n ((((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val)) * (bA.repr x i * y_part j s)) *
            (c_Y (Multiplicative.ofAdd d) * superMonomial u_split (extRed P_red + Q))) (val β, k) (E ν)) =
        ∑ Q ∈ S_Q,
          (character d * bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d (extRed P_red + Q)) *
            coeff n ((((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val)) * (bA.repr x i * y_part j s)) *
              (c_Y (Multiplicative.ofAdd d) * superMonomial u_split (extRed P_red + Q))) (val β, k) (E ν) :=
      fun P_red => (Finset.sum_biUnion hdisj_Q).symm
    simp_rw [h1]
    rw [← Finset.sum_product']
    -- Extend `S_red i j k' d` to `S_P1_red d` (outside `S_red i j k' d`, `bulkCorrelatorCoefficient` is 0!)
    have hsub_prod : S_red i j k' d ×ˢ S_Q ⊆ S_P1_red d ×ˢ S_Q :=
      Finset.product_subset_product_left (fun P_red hP =>
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨k', Finset.mem_univ _, hP⟩⟩⟩)
    rw [Finset.sum_subset hsub_prod]
    · -- Now `pq ↦ extRed pq.1 + pq.2` is injective on `S_P1_red d ×ˢ S_Q`!
      symm
      dsimp only [S_P1]
      refine Finset.sum_image fun pq₁ hpq₁ pq₂ hpq₂ heq => ?_
      rcases Finset.mem_biUnion.mp (Finset.mem_product.mp hpq₁).2 with ⟨r₁, _, hr₁⟩
      rcases Finset.mem_biUnion.mp (Finset.mem_product.mp hpq₂).2 with ⟨r₂, _, hr₂⟩
      have h1' := (hQ_sum pq₁.2 r₁ hr₁).2.1 pq₁.1
      have h2' := (hQ_sum pq₂.2 r₂ hr₂).2.1 pq₂.1
      exact Prod.ext (h1'.1.symm.trans ((congrArg resRed heq).trans h2'.1))
        (h1'.2.symm.trans ((congrArg resDiv heq).trans h2'.2))
    · intro pq hpq hnot
      have hPred_not : pq.1 ∉ S_red i j k' d := fun hm =>
        hnot (Finset.mem_product.mpr ⟨hm, (Finset.mem_product.mp hpq).2⟩)
      have ha0 : a i j k' (Multiplicative.ofAdd d) pq.1 = 0 := by
        by_contra hne; exact hPred_not ((Set.Finite.mem_toFinset _).mpr hne)
      rcases Finset.mem_biUnion.mp (Finset.mem_product.mp hpq).2 with ⟨r, _, hQr⟩
      have hP1_mem : extRed pq.1 + pq.2 ∈ S_P1 d := Finset.mem_image.mpr ⟨pq, hpq, rfl⟩
      have hP1_0 := hSP1_zero d _ hP1_mem
      have hP1_odd := hSP1_odd d _ hP1_mem
      have hdiv := hdiv_eq i j k' (Multiplicative.ofAdd d) (extRed pq.1 + pq.2) hP1_0 hP1_odd
      have hred_eq : (fun t => if t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then (extRed pq.1 + pq.2) t else 0) =
          (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then pq.1 ⟨t, ht⟩ else 0) := by
        funext t
        by_cases ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2
        · rw [ite_eq_left ht, dite_eq_left ht]; exact congrFun ((hQ_sum pq.2 r hQr).2.1 pq.1).1 ⟨t, ht⟩
        · rw [ite_eq_right ht, dite_eq_right ht]
      rw [hred_eq] at hdiv
      have ha_odd : ∀ t : J_sub, Odd (deg t.1) → pq.1 t ≤ 1 := fun t ht => by
        have hle := hP1_odd t.1 ht
        have hres := congrFun ((hQ_sum pq.2 r hQr).2.1 pq.1).1 t
        dsimp only [resRed] at hres
        rwa [← hres]
      rw [ha_def, ite_eq_left ha_odd] at ha0
      change bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d _ = 0 at ha0
      have hdiv' : bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d (extRed pq.1 + pq.2) =
          bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d
            (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then pq.1 ⟨t, ht⟩ else 0) * _ := hdiv
      rw [hdiv', ha0, zero_mul, mul_zero, zero_mul]
  -- Rewrite LHS using `hstar_expand`, `hceval_coeff`, and `hsum_P1_eq`
  have hLHS_rew : fam (star x y) n (val β, k) (E ν) =
      ∑ d ∈ S_d, ∑ P₁ ∈ (S_P1 d).attach, ∑ i : Fin (L + 1),
        ∑ j : Fin (L + 1), ∑ s : ZMod 2, ∑ k' : Fin (L + 1),
          ((character d * bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d P₁.1) *
            coeff n ((((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val)) * (bA.repr x i * y_part j s)) *
              (c_Y (Multiplicative.ofAdd d) * superMonomial u_split P₁.1)) (val β, k) (E ν)) •
            eCoh ((quantumPoincareBasis Y φ).2.1 k') := by
    rw [hstar_expand]
    simp_rw [hceval_coeff, hsum_P1_eq, Finset.sum_smul]
    conv_lhs =>
      arg 2; ext i; arg 2; ext j; arg 2; ext s
      rw [Finset.sum_comm]
      arg 2; ext d; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i; arg 2; ext j
      rw [Finset.sum_comm]
      arg 2; ext d; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
      arg 2; ext d; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm, ← Finset.sum_attach (S_P1 d)]
  -- Apply `star_rhs_finset_assembly`!
  rw [hLHS_rew]
  refine star_rhs_finset_assembly val hval hvadd θ Y φ deg hφ hunit B cor hIn
    exponent hexp_rng character τ t
    (fun i l' m' => coeff 0 (bA.repr x i) l' m')
    (fun j n' l' m' => coeff n' (bA.repr y j) l' m')
    (fun j s n' l' m' => coeff n' (y_part j s) l' m')
    (fun j n' l' m' => by rw [← hcoeff_sum, ← hy_decomp j])
    (fun j s n' l' m' hne => by
      rw [hy_part_eq_ite j s n' (l', m')] at hne
      by_contra h0; rw [h0, ite_self] at hne; exact hne rfl)
    (fun i l' k' m' hl => hcoeff_out 0 (bA.repr x i) (l', k') m' hl)
    (fun i β' m' => by obtain ⟨b, hb⟩ := hcoeff_Mbd (bA.repr x i) β' m'; exact ⟨b, fun k' hk' => hb k' hk' 0⟩)
    (fun j n' l' k' m' hl => hcoeff_out n' (bA.repr y j) (l', k') m' hl)
    (fun j β' m' => hcoeff_Mbd (bA.repr y j) β' m')
    (fun r hr l' k' m' hl => by rw [← hu_split_coeff0 r hr]; exact hcoeff_out 0 (u_split r) (l', k') m' hl)
    (fun r hr β' m' => by
      obtain ⟨b, hb⟩ := hcoeff_Mbd (u_split r) β' m'
      exact ⟨b, fun k' hk' => by rw [← hu_split_coeff0 r hr]; exact hb k' hk' 0⟩)
    v_poly hv_poly β k (E ν) n S_d S_P1 hSP1_zero hSP1_odd
    (fun d i j k' n' ψ φ' P₁ Λ₁ hP0 hPodd hlen hsum hcor_ne hYne hXne hτne => by
      have hUne : ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map
          fun w => coeff 0 (u_split w.2) w.1.1 w.1.2).prod ≠ 0 := by
        have hlist_eq : ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map
            fun w => coeff 0 (u_split w.2) w.1.1 w.1.2) =
            ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map
              fun w => bas.repr (τ w.1.1 w.1.2) w.2) := by
          apply List.ext_getElem (by simp)
          intro a' ha1 ha2
          have ha_zip : a' < (Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).length := by simpa using ha1
          simp only [List.getElem_map]
          have hr0 : ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)))[a']'ha_zip).2 ≠ 0 := by
            have hmem : ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·)))[a']'ha_zip).2 ∈
                P₁.toMultiset.sort (· ≤ ·) := (List.of_mem_zip (List.getElem_mem ha_zip)).2
            rw [Multiset.mem_sort, Finsupp.mem_toMultiset, Finsupp.mem_support_iff] at hmem
            intro h'; rw [h'] at hmem; exact hmem hP0
          exact hu_split_coeff0 _ hr0 _ _
        rw [hlist_eq]
        exact hτne
      obtain ⟨βd, hβd⟩ := hexp_rng d
      have hsum' : ((val βd, (exponent d).2), (0 : J →₀ ℕ)) + ψ + φ' + Λ₁.sum = ((val β, k), E ν) := by
        have heq : exponent d = (val βd, (exponent d).2) := Prod.ext hβd.symm rfl
        have h1 := hsum
        rwa [heq] at h1
      obtain ⟨_, hdiv_le, _⟩ := hRKij i j βd (exponent d).2 n' ψ φ' P₁ Λ₁ hP0 hPodd hlen hsum' hYne hXne hUne
      have hdiv_s := hdiv_eq i j k' (Multiplicative.ofAdd d) P₁ hP0 hPodd
      have hred_ne : a i j k' (Multiplicative.ofAdd d) (resRed P₁) ≠ 0 := by
        rw [ha_def, ite_eq_left (fun (t : J_sub) ht => hPodd t.1 ht)]
        intro h0
        have hfun : (fun t => if t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P₁ t else 0) =
            (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then resRed P₁ ⟨t, ht⟩ else 0) := by
          funext t; split_ifs <;> rfl
        rw [hfun] at hdiv_s
        have hdiv_s' : bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d P₁ =
            bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d
              (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then resRed P₁ ⟨t, ht⟩ else 0) * _ := hdiv_s
        change bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k' d _ = 0 at h0
        rw [h0, zero_mul] at hdiv_s'
        exact hcor_ne hdiv_s'
      have hd_mem : d ∈ S_d := hSd_mem d i j k' n' ψ φ' P₁ Λ₁ hP0 hPodd hlen hsum hred_ne hYne hXne hτne
      have hQ_mem : resDiv P₁ ∈ S_Q := by
        let rQ := (resDiv P₁).sum fun _ c => c
        have hrQ_le : rQ ≤ R_max := by
          have hrQ_eq : rQ = P₁.sum fun t c => if t ≠ 0 ∧ deg t = 2 then c else 0 := by
            dsimp only [rQ, resDiv]
            rw [Finsupp.sum, Finsupp.sum]
            refine (Finset.sum_subset (Finset.subset_univ _) fun t _ ht =>
              Finsupp.notMem_support_iff.mp ht).trans ?_
            refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ _) fun t _ ht => by
              rw [Finsupp.notMem_support_iff.mp ht]; simp).symm
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [Finsupp.equivFunOnFinite_symm_apply_apply]
            have hiff : (t ≠ 0 ∧ deg t = 2) ↔ (t ≠ 0 ∧ (deg t : ℤ) = 2) := by
              constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by exact_mod_cast h2⟩
            simp [hiff]
          rw [hrQ_eq]
          exact le_trans hdiv_le (hR_le _ _)
        refine Finset.mem_biUnion.mpr ⟨rQ, Finset.mem_range.mpr (Nat.lt_succ_of_le hrQ_le), ?_⟩
        refine Finset.mem_finsuppAntidiag'.mpr ⟨rfl, fun t ht => ?_⟩
        rw [Finsupp.mem_support_iff] at ht
        simp only [resDiv, Finsupp.equivFunOnFinite_symm_apply_apply] at ht
        by_contra hnot
        have hnot' : ¬ (t ≠ 0 ∧ (deg t : ℤ) = 2) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [ite_eq_right hnot'] at ht
        exact ht rfl
      refine ⟨hd_mem, Finset.mem_image.mpr ⟨(resRed P₁, resDiv P₁),
        Finset.mem_product.mpr ⟨?_, hQ_mem⟩, hP1_split P₁ hP0⟩⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_biUnion.mpr ⟨k', Finset.mem_univ _, (Set.Finite.mem_toFinset _).mpr hred_ne⟩⟩⟩)
    (fun i j s d P₁ => coeff n ((((-1 : A) ^ (((deg i : ℤ) : ZMod 2).val * s.val)) *
      (bA.repr x i * y_part j s)) * (c_Y (Multiplicative.ofAdd d) * superMonomial u_split P₁)) (val β, k) (E ν))
    (fun i j s d P₁ hP0 => (hsingle_eval i j s d P₁ hP0).2)

end HodgeAtoms.BlowupCoefficientRings
