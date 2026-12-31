module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_homogeneous
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.restricted_degrees_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api

public section

open scoped BigOperators Classical
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Bulk[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})

/-- Abstract assembly of the restricted degree bounds for a continuous substitution map
`σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ` fixing Laurent scalars and
curve monomials and sending each bulk generator to a degree-compatible linear combination of
finite-slice inverse series elements `v i`. -/
theorem restrictedDegrees_of_regularComparison
    {du : ℤ} (hdu_neg : du < 0)
    (laur : LaurentGradedCompletionData ℂ 2 du)
    {D : Type} [AddCommMonoid D] {degD : D →+ ℤ} {wtD wtDτ : D →+ ℝ}
    {d dτ : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtD d)
    (dataτ : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtDτ dτ)
    (latDeg : D → ℤ) (hlatDeg : ∀ β, degD β = latDeg β)
    {IX IZ : Type} (degX : IX → ℕ) (degZ : IZ → ℕ) (r : ℕ)
    {K : Type} [Fintype K]
    (inlK : IX → K) (inrK : Fin (r - 1) → IZ → K)
    (columnDegree : K → ℕ)
    (τIndex : K ↪ Pos) (hdτ : ∀ i, dτ (τIndex i) = columnDegree i)
    (coords : K → Pos → ℂ)
    (hcoord : ∀ i a, coords i a ≠ 0 → d a = columnDegree i)
    (stride : ℤ) (hstride0 : stride ≠ 0)
    (Vcoeff : K → D → (K →₀ ℕ) → ℤ → ℂ)
    (hweights : ∀ i (c : D) (n : K →₀ ℕ) (t : ℤ),
      (∀ j, Odd (columnDegree j) → n j ≤ 1) →
      Vcoeff i c n t ≠ 0 →
      latDeg c + du * (stride * t) +
          n.sum (fun j m => (m : ℤ) * (2 - (columnDegree j : ℤ))) =
        2 - (columnDegree i : ℤ) ∧
      n.sum (fun j m => (m : ZMod 2) * (columnDegree j : ZMod 2)) =
        (columnDegree i : ZMod 2)) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (v : K → {x : coneBulkCompletedAlgebra dataτ //
        x ∈ finiteConeBulkCompletion dataτ (Finset.univ.map τIndex)})
      (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ),
      (∀ (i : K) (β : D) (n : K →₀ ℕ) (z : ℕ) (k : ℤ),
        (∀ j, Odd (columnDegree j) → n j ≤ 1) →
        laur.presentation.coefficient z k (coneBulkCoefficient dataτ β
          ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
            (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j))) (v i).val) =
          if z = 0 ∧ stride ∣ k then Vcoeff i β n (k / stride) else 0) →
      (∀ x, σ (laurentConeBulkScalar du laur D degD wtD d data x) =
        laurentConeBulkScalar du laur D degD wtDτ dτ dataτ x) →
      (∀ β : D, σ ((laurentConeBulkGenerators du laur D degD wtD d data).2.2.1 β) =
        (laurentConeBulkGenerators du laur D degD wtDτ dτ dataτ).2.2.1 β) →
      (∀ a, σ ((laurentConeBulkGenerators du laur D degD wtD d data).2.2.2 a) =
        ∑ i : K, coords i a • (v i).val) →
      (∀ n, ∃ m, ∀ x : coneBulkCompletedAlgebra data,
        ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x)) →
      ∀ (entry : K → K → coneBulkCompletedAlgebra data),
      (∀ (inp : K) (β : D) (ν : Bulk[d]) (z : ℕ) (k : ℤ) (i : IX),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (entry inp (inlK i))) ≠ 0 →
        (latDeg β + k * du) +
            (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
              ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) +
            2 * (z : ℤ) + (degX i : ℤ) = (columnDegree inp : ℤ) ∧
        (ν.2.card : ZMod 2) + (degX i : ZMod 2) = (columnDegree inp : ZMod 2)) →
      (∀ (inp : K) (j : Fin (r - 1)) (β : D) (ν : Bulk[d]) (z : ℕ) (k : ℤ) (i : IZ),
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν (entry inp (inrK j i))) ≠ 0 →
        (latDeg β + k * du) +
            (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
              ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) +
            2 * (z : ℤ) + (degZ i : ℤ) = (columnDegree inp : ℤ) - (r : ℤ) ∧
        (ν.2.card : ZMod 2) + (degZ i : ZMod 2) = (columnDegree inp : ZMod 2)) →
      (∀ (inp : K) (β : D) (ν : Bulk[dτ]) (z : ℕ) (k : ℤ) (i : IX),
        laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν (σ (entry inp (inlK i)))) ≠ 0 →
        (latDeg β + k * du) +
            (ν.1.sum (fun n m => (m : ℤ) * (2 - (dτ n.val : ℤ))) +
              ∑ n ∈ ν.2, (2 - (dτ n.val : ℤ))) +
            2 * (z : ℤ) + (degX i : ℤ) = (columnDegree inp : ℤ)) ∧
      (∀ (inp : K) (j : Fin (r - 1)) (β : D) (ν : Bulk[dτ]) (z : ℕ) (k : ℤ) (i : IZ),
        laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν (σ (entry inp (inrK j i)))) ≠ 0 →
        (latDeg β + k * du) +
            (ν.1.sum (fun n m => (m : ℤ) * (2 - (dτ n.val : ℤ))) +
              ∑ n ∈ ν.2, (2 - (dτ n.val : ℤ))) +
            2 * (z : ℤ) + (degZ i : ℤ) = (columnDegree inp : ℤ) - (r : ℤ)) := by
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  intro v σ hhasSeries hσscalars hσcurve hσbulk hcont entry hbase hcenter
  let coeffτ (y : coneBulkCompletedAlgebra dataτ) (β : D) (ν : Bulk[dτ]) (z : ℕ) (k : ℤ) : ℂ :=
    laur.presentation.coefficient z k (coneBulkCoefficient dataτ β ν y)
  have hcoeff_sum : ∀ (a : Pos) (c : D) (mb : Bulk[dτ]) (p : ℕ) (k : ℤ),
      coeffτ (∑ i : K, coords i a • (v i).val) c mb p k =
        ∑ i : K, coords i a * coeffτ (v i).val c mb p k := by
    intro a c mb p k
    change laur.presentation.coefficient p k
      (coneBulkCoefficient dataτ c mb (∑ i : K, coords i a • (v i).val)) =
      ∑ i : K, coords i a *
        laur.presentation.coefficient p k (coneBulkCoefficient dataτ c mb (v i).val)
    rw [map_sum (coneBulkCoefficient dataτ c mb),
      map_sum (laur.presentation.coefficient p k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
  have hsupp_zero : ∀ (i : K) (c : D) (mb : Bulk[dτ]) (p : ℕ) (k : ℤ),
      (∃ a0 ∈ mb.1.support, a0.val ∉ Finset.univ.map τIndex) ∨
        (∃ a0 ∈ mb.2, a0.val ∉ Finset.univ.map τIndex) →
      coeffτ (v i).val c mb p k = 0 := by
    intro i c mb p k h
    have hcone : coneBulkCoefficient dataτ c mb (v i).val = 0 :=
      (mem_finiteConeBulkCompletion dataτ (Finset.univ.map τIndex) (v i).val).mp (v i).2 c mb h
    change laur.presentation.coefficient p k
      (coneBulkCoefficient dataτ c mb (v i).val) = 0
    rw [hcone, map_zero]
  have h4_lat : ∀ (a : Pos) (c : D) (mb : Bulk[dτ]) (p : ℕ) (k : ℤ),
      coeffτ (σ ((laurentConeBulkGenerators du laur D degD wtD d data).2.2.2 a)) c mb p k ≠ 0 →
      2 * (p : ℤ) + k * du + latDeg c +
        (CountableSuperPolynomialAlgebra.monomialBidegree dτ mb).1 =
        2 - (d a : ℤ) ∧
      (mb.2.card : ZMod 2) = (d a : ZMod 2) :=
    restrictedDegrees_source_bulk (K := K) (D := D) (Rτ := coneBulkCompletedAlgebra dataτ)
      d dτ columnDegree τIndex hdτ coords hcoord du stride hstride0 latDeg Vcoeff hweights
      (fun i => (v i).val)
      (fun a => σ ((laurentConeBulkGenerators du laur D degD wtD d data).2.2.2 a))
      hσbulk coeffτ hcoeff_sum hsupp_zero hhasSeries
  have h4 : ∀ (a : Pos) (c : D) (mb : Bulk[dτ]) (p : ℕ) (k : ℤ),
      laur.presentation.coefficient p k
        (coneBulkCoefficient dataτ c mb
          (σ ((laurentConeBulkGenerators du laur D degD wtD d data).2.2.2 a))) ≠ 0 →
      2 * (p : ℤ) + k * du + degD c +
        (CountableSuperPolynomialAlgebra.monomialBidegree dτ mb).1 =
        2 - (d a : ℤ) ∧
      (mb.2.card : ZMod 2) = (d a : ZMod 2) := by
    intro a c mb p k hne
    rw [hlatDeg c]
    exact h4_lat a c mb p k hne
  have h2 : ∀ x : ZMod 2, x + x = 0 := fun x =>
    by rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  refine ⟨?_, ?_⟩
  · intro inp β ν z k i hcn
    have hW : ∀ c mb p n, laur.presentation.coefficient p n
        (coneBulkCoefficient data c mb (entry inp (inlK i))) ≠ 0 →
        2 * (p : ℤ) + n * du + degD c +
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 =
          (columnDegree inp : ℤ) - (degX i : ℤ) ∧
        (mb.2.card : ZMod 2) = (columnDegree inp : ZMod 2) + (degX i : ZMod 2) := by
      intro c mb p n hsrc
      obtain ⟨hdeg, hpar⟩ := hbase inp c mb p n i hsrc
      have hweight : (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 =
          mb.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
            ∑ n ∈ mb.2, (2 - (d n.val : ℤ)) := by
        rw [CountableSuperPolynomialAlgebra.monomialBidegree_def]
      have hA : 2 * (p : ℤ) + n * du + degD c +
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 =
          (columnDegree inp : ℤ) - (degX i : ℤ) := by
        rw [hlatDeg c, hweight]
        linarith only [hdeg]
      have hB : (mb.2.card : ZMod 2) = (columnDegree inp : ZMod 2) + (degX i : ZMod 2) :=
        calc (mb.2.card : ZMod 2)
            = (mb.2.card : ZMod 2) + ((degX i : ZMod 2) + (degX i : ZMod 2)) := by
              rw [h2 _, add_zero]
          _ = ((mb.2.card : ZMod 2) + (degX i : ZMod 2)) + (degX i : ZMod 2) := by
              rw [add_assoc]
          _ = (columnDegree inp : ZMod 2) + (degX i : ZMod 2) := by rw [hpar]
      exact ⟨hA, hB⟩
    have hconcl := coneBulkMap_homogeneous hdu_neg laur data dataτ σ hσscalars hσcurve hcont h4
      ((columnDegree inp : ℤ) - (degX i : ℤ)) ((columnDegree inp : ZMod 2) + (degX i : ZMod 2))
      (entry inp (inlK i)) hW β ν z k hcn
    have hWt : 2 * (z : ℤ) + k * du + degD β +
        (CountableSuperPolynomialAlgebra.monomialBidegree dτ ν).1 =
        (columnDegree inp : ℤ) - (degX i : ℤ) := hconcl.1
    rw [hlatDeg β, CountableSuperPolynomialAlgebra.monomialBidegree_def] at hWt
    dsimp only at hWt
    linarith only [hWt]
  · intro inp j β ν z k i hcn
    have hW : ∀ c mb p n, laur.presentation.coefficient p n
        (coneBulkCoefficient data c mb (entry inp (inrK j i))) ≠ 0 →
        2 * (p : ℤ) + n * du + degD c +
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 =
          (columnDegree inp : ℤ) - (r : ℤ) - (degZ i : ℤ) ∧
        (mb.2.card : ZMod 2) = (columnDegree inp : ZMod 2) + (degZ i : ZMod 2) := by
      intro c mb p n hsrc
      obtain ⟨hdeg, hpar⟩ := hcenter inp j c mb p n i hsrc
      have hweight : (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 =
          mb.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
            ∑ n ∈ mb.2, (2 - (d n.val : ℤ)) := by
        rw [CountableSuperPolynomialAlgebra.monomialBidegree_def]
      have hA : 2 * (p : ℤ) + n * du + degD c +
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 =
          (columnDegree inp : ℤ) - (r : ℤ) - (degZ i : ℤ) := by
        rw [hlatDeg c, hweight]
        linarith only [hdeg]
      have hB : (mb.2.card : ZMod 2) = (columnDegree inp : ZMod 2) + (degZ i : ZMod 2) :=
        calc (mb.2.card : ZMod 2)
            = (mb.2.card : ZMod 2) + ((degZ i : ZMod 2) + (degZ i : ZMod 2)) := by
              rw [h2 _, add_zero]
          _ = ((mb.2.card : ZMod 2) + (degZ i : ZMod 2)) + (degZ i : ZMod 2) := by
              rw [add_assoc]
          _ = (columnDegree inp : ZMod 2) + (degZ i : ZMod 2) := by rw [hpar]
      exact ⟨hA, hB⟩
    have hconcl := coneBulkMap_homogeneous hdu_neg laur data dataτ σ hσscalars hσcurve hcont h4
      ((columnDegree inp : ℤ) - (r : ℤ) - (degZ i : ℤ))
      ((columnDegree inp : ZMod 2) + (degZ i : ZMod 2))
      (entry inp (inrK j i)) hW β ν z k hcn
    have hWt : 2 * (z : ℤ) + k * du + degD β +
        (CountableSuperPolynomialAlgebra.monomialBidegree dτ ν).1 =
        (columnDegree inp : ℤ) - (r : ℤ) - (degZ i : ℤ) := hconcl.1
    rw [hlatDeg β, CountableSuperPolynomialAlgebra.monomialBidegree_def] at hWt
    dsimp only at hWt
    linarith only [hWt]

end HodgeAtoms
