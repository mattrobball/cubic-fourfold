module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.restricted_degrees_base

public section

open HodgeAtoms
open scoped BigOperators Classical

namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Bulk[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})

/-- Degree and parity of the source bulk generators after a degree-preserving substitution:
a nonzero coefficient of the sum `∑ coords i a • v i`, where the coordinate `coords i a`
can be nonzero only when `d a = columnDegree i`, and `v i` has the series coefficients of
the inverse with the weights of `hweights`, has degree `2 - d a` and parity `d a`. -/
theorem restrictedDegrees_source_bulk
    {K : Type*} [Fintype K]
    {D Rτ : Type*} [AddCommMonoid Rτ] [Module ℂ Rτ]
    (d dτ : Pos → ℕ) (columnDegree : K → ℕ)
    (τIndex : K ↪ Pos) (hdτ : ∀ i, dτ (τIndex i) = columnDegree i)
    (coords : K → Pos → ℂ)
    (hcoord : ∀ i a, coords i a ≠ 0 → d a = columnDegree i)
    (du stride : ℤ) (hstride0 : stride ≠ 0)
    (latDeg : D → ℤ)
    (Vcoeff : K → D → (K →₀ ℕ) → ℤ → ℂ)
    (hweights : ∀ i (c : D) (n : K →₀ ℕ) (t : ℤ),
      (∀ j, Odd (columnDegree j) → n j ≤ 1) →
      Vcoeff i c n t ≠ 0 →
      latDeg c + du * (stride * t) +
          n.sum (fun j m => (m : ℤ) * (2 - (columnDegree j : ℤ))) =
        2 - (columnDegree i : ℤ) ∧
      n.sum (fun j m => (m : ZMod 2) * (columnDegree j : ZMod 2)) =
        (columnDegree i : ZMod 2))
    (v : K → Rτ)
    (src : Pos → Rτ)
    (hσbulk : ∀ a, src a = ∑ i : K, coords i a • v i)
    (coeffτ : Rτ → D → Bulk[dτ] → ℕ → ℤ → ℂ)
    (hcoeff_sum : ∀ (a : Pos) (c : D) (mb : Bulk[dτ]) (p : ℕ) (k : ℤ),
      coeffτ (∑ i : K, coords i a • v i) c mb p k =
        ∑ i : K, coords i a * coeffτ (v i) c mb p k)
    (hsupp_zero : ∀ (i : K) (c : D) (mb : Bulk[dτ]) (p : ℕ) (k : ℤ),
      (∃ a0 ∈ mb.1.support, a0.val ∉ Finset.univ.map τIndex) ∨
        (∃ a0 ∈ mb.2, a0.val ∉ Finset.univ.map τIndex) →
      coeffτ (v i) c mb p k = 0)
    (hseries : ∀ (i : K) (c : D) (n : K →₀ ℕ) (p : ℕ) (k : ℤ),
      (∀ j, Odd (columnDegree j) → n j ≤ 1) →
      coeffτ (v i) c
        ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
          (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j))) p k =
        if p = 0 ∧ stride ∣ k then Vcoeff i c n (k / stride) else 0) :
    ∀ (a : Pos) (c : D) (mb : Bulk[dτ]) (p : ℕ) (k : ℤ),
      coeffτ (src a) c mb p k ≠ 0 →
      2 * (p : ℤ) + k * du + latDeg c +
          (CountableSuperPolynomialAlgebra.monomialBidegree dτ mb).1 =
        2 - (d a : ℤ) ∧
      (mb.2.card : ZMod 2) = (d a : ZMod 2) := by
  intro a c mb p k hcn
  rw [hσbulk a] at hcn
  rw [hcoeff_sum a c mb p k] at hcn
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcn
  have hcoord0 : coords i a ≠ 0 := fun h => hi (by rw [h, zero_mul])
  have hw0 : coeffτ (v i) c mb p k ≠ 0 := fun h => hi (by rw [h, mul_zero])
  have hdcol : d a = columnDegree i := hcoord i a hcoord0
  have hsupp : (∀ a0 ∈ mb.1.support, a0.val ∈ Finset.univ.map τIndex) ∧
      (∀ a0 ∈ mb.2, a0.val ∈ Finset.univ.map τIndex) := by
    refine ⟨fun a0 ha0 => ?_, fun a0 ha0 => ?_⟩
    · by_contra hnot
      exact hw0 (hsupp_zero i c mb p k (Or.inl ⟨a0, ha0, hnot⟩))
    · by_contra hnot
      exact hw0 (hsupp_zero i c mb p k (Or.inr ⟨a0, ha0, hnot⟩))
  obtain ⟨n, hnbound, hmb⟩ := bulkIndex_reconstruction hdτ mb hsupp
  rw [hmb] at hw0 ⊢
  obtain ⟨hBdeg, hBpar⟩ := mbOf_bidegree hdτ n hnbound
  have hseries0 : coeffτ (v i) c
      ((Finsupp.mapDomain τIndex n).subtypeDomain (fun j => Even (dτ j)),
        (Finsupp.mapDomain τIndex n).support.subtype (fun j => Odd (dτ j))) p k =
      if p = 0 ∧ stride ∣ k then Vcoeff i c n (k / stride) else 0 :=
    hseries i c n p k hnbound
  have hpsk : p = 0 ∧ stride ∣ k := by
    by_contra hneg'
    rw [hseries0, if_neg hneg'] at hw0
    exact hw0 rfl
  have hVcoeff : Vcoeff i c n (k / stride) ≠ 0 := by
    rw [hseries0, if_pos hpsk] at hw0
    exact hw0
  obtain ⟨hp0, hk⟩ := hpsk
  obtain ⟨t, rfl⟩ := hk
  rw [hp0] at ⊢
  simp only [Nat.cast_zero, mul_zero, zero_add] at ⊢
  have hst : stride * t / stride = t := Int.mul_ediv_cancel_left t hstride0
  rw [hst] at hVcoeff
  obtain ⟨hWdeg, hWpar⟩ := hweights i c n t hnbound hVcoeff
  have hcast : ((d a : ℕ) : ℤ) = (columnDegree i : ℤ) := congrArg Int.ofNat hdcol
  have hcastN : ((d a : ℕ) : ZMod 2) = ((columnDegree i : ℕ) : ZMod 2) :=
    congrArg (Nat.cast : ℕ → ZMod 2) hdcol
  refine ⟨?_, ?_⟩
  · rw [hBdeg]
    have hfull : (stride : ℤ) * t * du = du * (stride * t) := by ring
    rw [hfull, hcast, add_comm (du * (stride * t)) (latDeg c)]
    exact hWdeg
  · rw [hBpar, hWpar]
    exact hcastN.symm

end HodgeAtoms

