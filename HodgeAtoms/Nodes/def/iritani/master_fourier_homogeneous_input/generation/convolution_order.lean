module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.action.coefficient.basic
public import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.recognition
import HodgeAtoms.Nodes.«def».iritani.graded_novikov_bulk.convolution_equiv

public section

open scoped BigOperators TensorProduct

namespace HodgeAtoms

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])

variable {H : Type} [AddCommGroup H] [Module ℂ H] {M : Type} [AddCommMonoid M]
  [Finset.HasAntidiagonal M] (d : {a : ℕ // 0 < a} → ℕ)

/-- The signed convolution of a family of coefficients with a kernel. -/
noncomputable def bulkKernelConvolution (K : M → BulkIndex[d] → (H →ₗ[ℂ] H))
    (f : M → BulkIndex[d] → H) (q : M) (mb : BulkIndex[d]) : H :=
  ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1, ∑ t ∈ mb.2.powerset,
    oddMonomialSign d (mb.2 \ t) t • K e.1 (p.1, t) (f e.2 (p.2, mb.2 \ t))

/-- The defining formula of the signed convolution. -/
theorem bulkKernelConvolution_def (K : M → BulkIndex[d] → (H →ₗ[ℂ] H))
    (f : M → BulkIndex[d] → H) (q : M) (mb : BulkIndex[d]) :
    bulkKernelConvolution d K f q mb =
      ∑ e ∈ Finset.antidiagonal q, ∑ p ∈ Finset.antidiagonal mb.1, ∑ t ∈ mb.2.powerset,
        oddMonomialSign d (mb.2 \ t) t • K e.1 (p.1, t) (f e.2 (p.2, mb.2 \ t)) := by
  rfl

omit [Finset.HasAntidiagonal M] in
/-- The strict componentwise order on pairs of a curve exponent and a bulk monomial is well
founded. -/
theorem bulkIndexBelow_wellFounded [Finset.HasAntidiagonal M] (wt : M →+ ℝ) (hwt : ∀ q, 0 ≤ wt q)
    (hwtpos : ∀ q : M, q ≠ 0 → 0 < wt q) (hcan : ∀ a b c : M, a + c = b + c → a = b) :
    WellFounded fun i j : M × BulkIndex[d] => (∃ e, e + i.1 = j.1) ∧ i.2 ≤ j.2 ∧ i ≠ j := by
  refine Subrelation.wf ?_ (measure fun i : M × BulkIndex[d] =>
    (Finset.antidiagonal i.1).card + gradedNovikovBulkMonomialSize d i.2).wf
  rintro ⟨q', m'⟩ ⟨q, m⟩ ⟨⟨e, he⟩, hm, hne⟩
  replace he : e + q' = q := he
  replace hm : m' ≤ m := hm
  obtain ⟨hm1, hm2⟩ := Prod.le_def.mp hm
  have hsub : m'.2 ⊆ m.2 := hm2
  have h := gradedNovikovBulkMeasure_lt wt d hwt hwtpos hcan (e := (e, q')) (q := q)
    (p := (m.1 - m'.1, m'.1)) (μ := m) (t := m.2 \ m'.2)
    (Finset.mem_antidiagonal.mpr he)
    (Finset.mem_antidiagonal.mpr (tsub_add_cancel_of_le hm1))
    (Finset.mem_powerset.mpr Finset.sdiff_subset) ?_
  · have hs : m.2 \ (m.2 \ m'.2) = m'.2 := Finset.sdiff_sdiff_eq_self hsub
    rw [hs] at h
    exact h
  · by_contra hcon
    push_neg at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    have h1' : e = 0 := h1
    have h2' : m.1 - m'.1 = 0 := h2
    refine hne (Prod.ext ?_ (Prod.ext ?_ ?_))
    · show q' = q
      rw [← he, h1', zero_add]
    · exact le_antisymm hm1 (tsub_eq_zero_iff_le.mp h2')
    · exact Finset.Subset.antisymm hsub (Finset.sdiff_eq_empty_iff_subset.mp h3)

/-- A signed convolution followed by an additive map vanishes when each of its terms does. -/
theorem bulkKernelConvolution_map_eq_zero {G : Type*} [AddCommGroup G] (π : H →+ G)
    (K : M → BulkIndex[d] → (H →ₗ[ℂ] H)) (f : M → BulkIndex[d] → H) (q : M) (mb : BulkIndex[d])
    (h : ∀ e q' μ m', e + q' = q → m' ≤ mb → π (K e μ (f q' m')) = 0) :
    π (bulkKernelConvolution d K f q mb) = 0 := by
  rw [bulkKernelConvolution_def, map_sum]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [map_zsmul, h e.1 e.2 (p.1, t) (p.2, mb.2 \ t) (Finset.mem_antidiagonal.mp he)
    (Prod.mk_le_mk.mpr ⟨?_, Finset.sdiff_subset⟩), smul_zero]
  rw [← Finset.mem_antidiagonal.mp hp]
  exact le_add_self

/-- If all terms of a signed convolution at `(a + q, m)` vanish after an additive map except the
one of the kernel at `(a, 0)`, the image of the convolution is this term. -/
theorem bulkKernelConvolution_map_eq_single {G : Type*} [AddCommGroup G] (π : H →+ G)
    (hcan : ∀ a b c : M, a + c = b + c → a = b)
    (K : M → BulkIndex[d] → (H →ₗ[ℂ] H)) (f : M → BulkIndex[d] → H) (a q : M) (mb : BulkIndex[d])
    (h : ∀ e q' μ m', e + q' = a + q → m' ≤ mb → (q' ≠ q ∨ m' ≠ mb) →
      π (K e μ (f q' m')) = 0) :
    π (bulkKernelConvolution d K f (a + q) mb) = π (K a (0, ∅) (f q mb)) := by
  classical
  rw [bulkKernelConvolution_def, map_sum]
  have hle (p : (EvenIdx[d] →₀ ℕ) × (EvenIdx[d] →₀ ℕ)) (hp : p ∈ Finset.antidiagonal mb.1)
      (t : Finset OddIdx[d]) : ((p.2, mb.2 \ t) : BulkIndex[d]) ≤ mb := by
    refine Prod.mk_le_mk.mpr ⟨?_, Finset.sdiff_subset⟩
    rw [← Finset.mem_antidiagonal.mp hp]
    exact le_add_self
  rw [Finset.sum_eq_single (a, q)]
  · rw [map_sum, Finset.sum_eq_single (0, mb.1)]
    · rw [map_sum, Finset.sum_eq_single ∅]
      · rw [Finset.sdiff_empty, oddMonomialSign_empty_right, one_zsmul]
      · intro t ht hne
        rw [map_zsmul, h a q _ _ rfl (hle _ (by simp) t) (Or.inr fun hcon => hne ?_), smul_zero]
        have h2 : mb.2 \ t = mb.2 := congrArg Prod.snd hcon
        have h3 : Disjoint mb.2 t := Finset.sdiff_eq_self_iff_disjoint.mp h2
        exact Finset.disjoint_self_iff_empty t |>.mp
          (h3.mono_left (Finset.mem_powerset.mp ht))
      · exact fun hcon => absurd (Finset.empty_mem_powerset _) hcon
    · intro p hp hne
      rw [map_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [map_zsmul, h a q _ _ rfl (hle p hp t) (Or.inr fun hcon => hne ?_), smul_zero]
      have h1 : p.2 = mb.1 := congrArg Prod.fst hcon
      have h2 := Finset.mem_antidiagonal.mp hp
      rw [h1] at h2
      exact Prod.ext (add_eq_right.mp h2) h1
    · exact fun hcon => absurd (Finset.mem_antidiagonal.mpr (zero_add _)) hcon
  · intro e he hne
    rw [map_sum]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun t _ => ?_
    have he' := Finset.mem_antidiagonal.mp he
    rw [map_zsmul, h e.1 e.2 _ _ he' (hle p hp t) (Or.inl fun hcon => hne ?_), smul_zero]
    rw [hcon] at he'
    exact Prod.ext (hcan _ _ _ he') hcon
  · exact fun hcon => absurd (Finset.mem_antidiagonal.mpr rfl) hcon

end HodgeAtoms
