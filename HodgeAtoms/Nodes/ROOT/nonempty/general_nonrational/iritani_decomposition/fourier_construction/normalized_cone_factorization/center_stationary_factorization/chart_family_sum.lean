module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_bulk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_complete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_homogeneous_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_sorted_bulk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_grading.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.chart_ring_complete.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api

public noncomputable section
open Filter
open scoped TensorProduct DirectSum Topology
open HodgeAtoms.BlowupCoefficientRings
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Pos" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : Pos // Even (d a)}
local notation "OddIdx[" d "]" => {a : Pos // Odd (d a)}
local notation "BBase[" d "]" =>
  ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)
local notation "CBulk[" d "]" => ((EvenIdx[d] →₀ ℕ) × (OddIdx[d] →₀ ℕ))
local notation "CIdx[" M "," d "]" => ((ℕ × ℤ) × M) × CBulk[d]
local notation "gen[" d "," e "," j "]" =>
  (if h : Even (d (e j)) then
    (Finsupp.single (⟨e j, h⟩ : EvenIdx[d]) 1, (∅ : Finset OddIdx[d]))
  else ((0 : EvenIdx[d] →₀ ℕ), ({⟨e j, Nat.not_even_iff_odd.mp h⟩} : Finset OddIdx[d])))


variable {Λ : Type} [AddCommGroup Λ] {QW : AddSubmonoid Λ} {degC : ↥QW →+ ℤ}
    {wt : ↥QW →+ ℝ} {d : Pos → ℕ} [Finset.HasAntidiagonal ↥QW]
    (tgt : @ConeBulkCompletionData ℂ inferInstance chartLaur.1 chartLaur.2.1 chartLaur.2.2.1
      chartLaur.2.2.2.1 ↥QW inferInstance degC wt d)
    {N : ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (bound : Λ → (Lex (Fin N × ℕ) →₀ ℕ) → ℕ)
    (hb0 : bound 0 0 = 0)
    (hsup : ∀ l ∈ QW, ∀ l' ∈ QW, ∀ m m',
      bound l m + bound l' m' ≤ bound (l + l') (m + m'))

local notation "Chart" => ↥(chartSubalgebra tgt e bound hb0 hsup)
local notation "Gr" => chartSubalgebraGrading tgt e bound hb0 hsup


local notation "J" => Lex (Fin N × ℕ)
local notation "bulk[" m "]" =>
  ((Finset.sort (Finsupp.support m) (· ≤ ·)).map fun j => BBase[d] gen[d,e,j] ^ (m j)).prod
local notation "raw[" k "," q "," m "]" =>
  ((chartLaurT k ⊗ₜ[ℂ] AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ] bulk[m])

/-- The sum of a function over a bulk monomial reindexed along the ordered-index
equivalence is the sum over the positive-integer exponent function. -/
theorem chartBulkToM_sum {d : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (b : CBulk[d]) {M : Type*} [AddCommMonoid M] (g : Lex (Fin N × ℕ) → ℕ → M) :
    (chartBulkToM e b).sum g = (chartBulkExponent b).sum fun a n => g (e.symm a) n := by
  classical
  have supp : (chartBulkToM e b).support =
      (chartBulkExponent b).support.map ⟨e.symm, e.symm.injective⟩ := by
    ext j
    constructor
    · intro hj
      rw [Finsupp.mem_support_iff, chartBulkToM_apply] at hj
      refine Finset.mem_map.mpr ⟨e j, Finsupp.mem_support_iff.mpr hj, ?_⟩
      exact Equiv.symm_apply_apply e j
    · intro hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
      rw [Finsupp.mem_support_iff, chartBulkToM_apply]
      show chartBulkExponent b (e (e.symm a)) ≠ 0
      rw [Equiv.apply_symm_apply]
      exact Finsupp.mem_support_iff.mp ha
  show Finset.sum (chartBulkToM e b).support (fun j => g j (chartBulkToM e b j)) =
    Finset.sum (chartBulkExponent b).support (fun a => g (e.symm a) (chartBulkExponent b a))
  rw [supp, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a ha
  show g (e.symm a) (chartBulkToM e b (e.symm a)) = g (e.symm a) (chartBulkExponent b a)
  rw [chartBulkToM_apply, Equiv.apply_symm_apply]

/-- The sum over a bulk exponent function splits into the sums over its even and
odd parts. -/
theorem chartBulkExponent_sum {d : Pos → ℕ} (b : CBulk[d]) {M : Type*} [AddCommMonoid M]
    (h : Pos → ℕ → M) (h0 : ∀ a, h a 0 = 0)
    (hadd : ∀ a n₁ n₂, h a (n₁ + n₂) = h a n₁ + h a n₂) :
    (chartBulkExponent b).sum h =
      b.1.sum (fun a n => h a.1 n) + b.2.sum (fun a n => h a.1 n) := by
  classical
  have hexp : chartBulkExponent b = b.1.mapDomain Subtype.val + b.2.mapDomain Subtype.val := by
    ext a
    by_cases ha : Even (d a)
    · rw [chartBulkExponent_apply_of_even b ha, Finsupp.add_apply]
      have h1 : (b.1.mapDomain Subtype.val) a = b.1 ⟨a, ha⟩ := by
        have h' := Finsupp.mapDomain_apply_of_injective (f := (Subtype.val : EvenIdx[d] → Pos))
          Subtype.val_injective b.1 ⟨a, ha⟩
        simpa using h'
      have h2 : (b.2.mapDomain Subtype.val) a = 0 := by
        rw [Finsupp.mapDomain_apply, Finsupp.sum]
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finsupp.single_apply]
        split_ifs with hxy
        · exfalso
          exact (Nat.not_odd_iff_even.mpr ha) (hxy ▸ x.2)
        · rfl
      rw [h1, h2, add_zero]
    · rw [chartBulkExponent_apply_of_not_even b ha, Finsupp.add_apply]
      have h1 : (b.1.mapDomain Subtype.val) a = 0 := by
        rw [Finsupp.mapDomain_apply, Finsupp.sum]
        apply Finset.sum_eq_zero
        intro x hx
        rw [Finsupp.single_apply]
        split_ifs with hxy
        · exfalso
          exact ha (hxy ▸ x.2)
        · rfl
      have h2 : (b.2.mapDomain Subtype.val) a = b.2 ⟨a, Nat.not_even_iff_odd.mp ha⟩ := by
        have h' := Finsupp.mapDomain_apply_of_injective (f := (Subtype.val : OddIdx[d] → Pos))
          Subtype.val_injective b.2 ⟨a, Nat.not_even_iff_odd.mp ha⟩
        simpa using h'
      rw [h1, h2, zero_add]
  rw [hexp, Finsupp.sum_add_index (fun a _ => h0 a) (fun a _ n₁ n₂ => hadd a n₁ n₂),
    Finsupp.sum_mapDomain_index (fun b => h0 b) (fun b m₁ m₂ => hadd b m₁ m₂),
    Finsupp.sum_mapDomain_index (fun b => h0 b) (fun b m₁ m₂ => hadd b m₁ m₂)]

/-- Reindexed along the ordered-index equivalence, the integer bidegree of a monomial
whose odd exponents are at most one is the sum of the weights `2 - d` counted with the
total exponents. -/
theorem chartBulkToM_monomialBidegree_fst {d : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (b : CBulk[d]) (hb : ∀ a, b.2 a ≤ 1) :
    (CountableSuperPolynomialAlgebra.monomialBidegree d (b.1, b.2.support)).1 =
      (chartBulkToM e b).sum fun j n => (n : ℤ) * (2 - (d (e j) : ℤ)) := by
  classical
  have hoddsum : (b.2.sum fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) =
      b.2.support.sum fun a => (2 - (d a.1 : ℤ)) := by
    show Finset.sum b.2.support (fun a => ((b.2 a : ℕ) : ℤ) * (2 - (d a.1 : ℤ))) =
      Finset.sum b.2.support fun a => 2 - (d a.1 : ℤ)
    apply Finset.sum_congr rfl
    intro a ha
    have hne : b.2 a ≠ 0 := Finsupp.mem_support_iff.mp ha
    have h1 : b.2 a = 1 := by
      have hle := hb a
      have hpos : 0 < b.2 a := Nat.pos_of_ne_zero hne
      omega
    rw [h1, Nat.cast_one, one_mul]
  rw [CountableSuperPolynomialAlgebra.monomialBidegree_def]
  show b.1.sum (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) + b.2.support.sum (fun a => 2 - (d a.1 : ℤ)) = _
  rw [← hoddsum, chartBulkToM_sum]
  simp only [Equiv.apply_symm_apply]
  rw [chartBulkExponent_sum b (fun a n => (n : ℤ) * (2 - (d a : ℤ)))
    (fun a => by simp) (fun a n₁ n₂ => by push_cast; ring)]

/-- For a monomial whose odd exponents are at most one, the mod-two exponent sum is the
number of odd indices with exponent one. -/
theorem chartBulkToM_sum_zmod_two {d : Pos → ℕ} (e : Lex (Fin N × ℕ) ≃ Pos)
    (b : CBulk[d]) (hb : ∀ a, b.2 a ≤ 1) :
    (chartBulkToM e b).sum (fun j n => (n : ZMod 2) * (d (e j) : ZMod 2)) =
      (b.2.support.card : ZMod 2) := by
  classical
  rw [chartBulkToM_sum]
  simp only [Equiv.apply_symm_apply]
  rw [chartBulkExponent_sum b (fun a n => (n : ZMod 2) * (d a : ZMod 2))
    (fun a => by simp) (fun a n₁ n₂ => by push_cast; ring)]
  have he0 : b.1.sum (fun a n => (n : ZMod 2) * (d a.1 : ZMod 2)) = 0 := by
    show Finset.sum b.1.support (fun a => (b.1 a : ZMod 2) * (d a.1 : ZMod 2)) = 0
    apply Finset.sum_eq_zero
    intro a _
    rw [Even.natCast_zmod_two a.2, mul_zero]
  have ho : b.2.sum (fun a n => (n : ZMod 2) * (d a.1 : ZMod 2)) =
      b.2.sum (fun a n => (n : ZMod 2)) :=
    Finsupp.sum_congr fun a _ => by rw [Odd.natCast_zmod_two a.2, mul_one]
  have hcard : b.2.sum (fun a n => (n : ZMod 2)) = (b.2.support.card : ZMod 2) := by
    show Finset.sum b.2.support (fun a => (b.2 a : ZMod 2)) = _
    have hcongr : ∀ a ∈ b.2.support, (b.2 a : ZMod 2) = (1 : ZMod 2) := by
      intro a ha
      have hne : b.2 a ≠ 0 := Finsupp.mem_support_iff.mp ha
      have h1 : b.2 a = 1 := by
        have hle := hb a
        have hpos : 0 < b.2 a := Nat.pos_of_ne_zero hne
        omega
      rw [h1, Nat.cast_one]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [he0, ho, hcard, zero_add]

/-- A family of coefficients on the sorted monomials of one bidegree, supported on the pole cone,
is the family of coefficients of an element of the chart, the sum of its monomials. -/
theorem exists_chart_family_sum
    [UniformSpace Chart] [IsUniformAddGroup Chart] [IsTopologicalRing Chart] [T2Space Chart]
    (δ : ℝ) (hδ : 0 < δ) (I : ℕ → Ideal Chart)
    (hI : ∀ n (x : Chart), x ∈ I n ↔ ∀ i, chartCoeffHom tgt i (x : ↥tgt.algebra) ≠ 0 →
      (n : ℝ) * δ ≤ chartIndexWeight wt e bound i)
    (hB : (𝓝 (0 : Chart)).HasBasis (fun _ => True) (fun n => (I n : Set Chart)))
    (hfin : ∀ B : ℝ, {i |
      i ∈ chartAllowed (dseq := d) (degC := degC) e bound hb0 hsup ∧
        chartIndexWeight wt e bound i < B}.Finite)
    (w : ℤ) (p : ZMod 2) (hc : IsComplete (Gr (w, p) : Set Chart))
    (c : ℤ × ↥QW × (J →₀ ℕ) → ℂ)
    (hcone : ∀ a, c a ≠ 0 → -(bound a.2.1.val a.2.2 : ℤ) ≤ a.1)
    (hdeg : ∀ a, c a ≠ 0 →
      degC a.2.1 - 2 * a.1 + (a.2.2.sum fun j n => (n : ℤ) * (2 - (d (e j) : ℤ))) = w)
    (hpar : ∀ a, c a ≠ 0 → ((a.2.2.sum fun j n => n * d (e j) : ℕ) : ZMod 2) = p) :
    ∃ x ∈ Gr (w, p), ∃ f : ℤ × ↥QW × (J →₀ ℕ) → Chart,
      (∀ a, chartAlgEquiv tgt (f a : ↥tgt.algebra) =
        c a • degreewiseCompletionCanonicalMap tgt.quotData raw[a.1,a.2.1,a.2.2]) ∧
      HasSum f x := by
  classical
  have key : ∀ a, c a ≠ 0 → ∀ i,
      chartCoeffHom tgt i ((chartAlgEquiv tgt).symm
        (c a • degreewiseCompletionCanonicalMap tgt.quotData raw[a.1, a.2.1, a.2.2])) ≠ 0 →
        i.1 = ((0, a.1), a.2.1) ∧ chartBulkToM e i.2 = a.2.2 := by
    intro a hca i hi
    have hcf : chartCoeffHom tgt i ((chartAlgEquiv tgt).symm
          (c a • degreewiseCompletionCanonicalMap tgt.quotData raw[a.1, a.2.1, a.2.2])) =
        c a * chartCoeffHom tgt i ((chartAlgEquiv tgt).symm
          (degreewiseCompletionCanonicalMap tgt.quotData raw[a.1, a.2.1, a.2.2])) := by
      rw [map_smul]
      by_cases h : ∀ a', i.2.2 a' ≤ 1
      · rw [chartCoeffHom_apply_of_le_one tgt i _ h, chartCoeffHom_apply_of_le_one tgt i _ h,
          map_smul, map_smul, chartLaurCoeff_smul]
      · rw [chartCoeffHom_apply_of_not_le_one tgt i _ h,
          chartCoeffHom_apply_of_not_le_one tgt i _ h, mul_zero]
    have hi' : chartCoeffHom tgt i ((chartAlgEquiv tgt).symm
        (degreewiseCompletionCanonicalMap tgt.quotData raw[a.1, a.2.1, a.2.2])) ≠ 0 := by
      intro h0
      exact hi (by rw [hcf, h0, mul_zero])
    exact chart_sorted_bulk_support tgt e a.1 a.2.1 a.2.2 i hi'
  have hfmem : ∀ a, (chartAlgEquiv tgt).symm
      (c a • degreewiseCompletionCanonicalMap tgt.quotData raw[a.1, a.2.1, a.2.2]) ∈
        chartSubalgebra tgt e bound hb0 hsup := by
    intro a
    rw [mem_chartSubalgebra_iff tgt e bound hb0 hsup]
    intro i hi
    by_cases hca : c a = 0
    · exfalso
      apply hi
      rw [hca, zero_smul, map_zero, map_zero]
    · obtain ⟨h1, h2⟩ := key a hca i hi
      rw [chartAllowed_mem_iff]
      refine ⟨?_, ?_⟩
      · rw [h1]
      · rw [h1, h2]
        exact hcone a hca
  let f : ℤ × ↥QW × (J →₀ ℕ) → Chart := fun a =>
    ⟨(chartAlgEquiv tgt).symm (c a • degreewiseCompletionCanonicalMap tgt.quotData
      raw[a.1, a.2.1, a.2.2]), hfmem a⟩
  have hfg : ∀ a, f a ∈ Gr (w, p) := by
    intro a
    rw [mem_chartSubalgebraGrading_iff tgt e bound hb0 hsup]
    apply chart_mem_grading_of_support
    intro i hi
    by_cases hca : c a = 0
    · exfalso
      apply hi
      have hfa0 : (f a : ↥tgt.algebra) = 0 := by
        show (chartAlgEquiv tgt).symm (c a • degreewiseCompletionCanonicalMap tgt.quotData
          raw[a.1, a.2.1, a.2.2]) = 0
        rw [hca, zero_smul, map_zero]
      rw [hfa0]
      exact map_zero _
    obtain ⟨⟨⟨n, k⟩, q⟩, b₁, b₂⟩ := i
    obtain ⟨hli, h2⟩ := key a hca _ hi
    have hn : n = 0 := congrArg (fun t => t.1.1) hli
    have hk : k = a.1 := congrArg (fun t => t.1.2) hli
    have hq : q = a.2.1 := congrArg (fun t => t.2) hli
    subst hn
    subst hk
    subst hq
    have hleC : ∀ a', (b₁, b₂).2 a' ≤ 1 := by
      intro a'
      by_contra hcon
      apply hi
      exact chartCoeffHom_apply_of_not_le_one tgt _ _ (by intro h; exact hcon (h a'))
    have hA : (CountableSuperPolynomialAlgebra.monomialBidegree d (b₁, b₂.support)).1 =
        a.2.2.sum fun j n => (n : ℤ) * (2 - (d (e j) : ℤ)) := by
      have h := chartBulkToM_monomialBidegree_fst e (b₁, b₂) hleC
      rw [h2] at h
      exact h
    rw [chartIndexDegree_apply, hA]
    have hw := hdeg a hca
    have hpar' := hpar a hca
    have hcard : ((b₂.support.card : ℕ) : ZMod 2) = p := by
      have hB := chartBulkToM_sum_zmod_two e (b₁, b₂) hleC
      rw [h2] at hB
      have hB2 : (a.2.2.sum fun j n => (n : ZMod 2) * (d (e j) : ZMod 2)) =
          (b₂.support.card : ZMod 2) := hB
      rw [← hpar', ← hB2]
      show (∑ j ∈ a.2.2.support, (a.2.2 j : ZMod 2) * (d (e j) : ZMod 2)) =
        ((∑ j ∈ a.2.2.support, a.2.2 j * d (e j) : ℕ) : ZMod 2)
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl (fun j _ => by rw [Nat.cast_mul])
    refine Prod.ext ?_ ?_
    · show 2 * (0 : ℤ) - 2 * a.1 + degC a.2.1 +
        a.2.2.sum (fun j n => (n : ℤ) * (2 - (d (e j) : ℤ))) = w
      linarith [hw]
    · exact hcard
  have hff : ∀ i, {a | chartCoeffHom tgt i (f a : ↥tgt.algebra) ≠ 0}.Finite := by
    intro i
    refine Set.Finite.subset (Set.finite_singleton (i.1.1.2, i.1.2, chartBulkToM e i.2)) (fun a ha => ?_)
    by_cases hca : c a = 0
    · exfalso
      apply ha
      have hfa0 : (f a : ↥tgt.algebra) = 0 := by
        show (chartAlgEquiv tgt).symm (c a • degreewiseCompletionCanonicalMap tgt.quotData
          raw[a.1, a.2.1, a.2.2]) = 0
        rw [hca, zero_smul, map_zero]
      rw [hfa0]
      exact map_zero _
    obtain ⟨h1, h2⟩ := key a hca i ha
    rw [Set.mem_singleton_iff]
    refine Prod.ext ?_ (Prod.ext ?_ h2.symm)
    · exact (congrArg (fun t => t.1.2) h1).symm
    · exact (congrArg (fun t => t.2) h1).symm
  have hfeq : ∀ a, chartAlgEquiv tgt (f a : ↥tgt.algebra) =
      c a • degreewiseCompletionCanonicalMap tgt.quotData raw[a.1, a.2.1, a.2.2] := by
    intro a
    show chartAlgEquiv tgt ((chartAlgEquiv tgt).symm _) = _
    exact AlgEquiv.apply_symm_apply _ _
  obtain ⟨x, hx, hsum, _⟩ := chartSubalgebra_homogeneous_sum tgt e bound hb0 hsup δ hδ I hI hB hfin
    (w, p) hc f hfg hff
  exact ⟨x, hx, f, hfeq, hsum⟩

end HodgeAtoms
