module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.bulk_coefficient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.bulk_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree

public section

open scoped BigOperators Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- For a bulk monomial whose nonzero coordinates all lie in `S`, the integer part of its
bidegree is the sum over `S` of `(2 - d(k))` times the multiplicity of `k`. -/
theorem monomialBidegree_fst_eq_sum_bulkMult
    (d : {a : ℕ // 0 < a} → ℕ)
    (S : Finset {k : ℕ // 0 < k})
    (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
    (hS : ∀ k, bulkMult d k mb ≠ 0 → k ∈ S) :
    (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 =
      ∑ k ∈ S, (2 - (d k : ℤ)) * (bulkMult d k mb : ℤ) := by
  classical
  let f : {k : ℕ // 0 < k} → ℤ := fun k =>
    (2 - (d k : ℤ)) * (bulkMult d k mb : ℤ)
  let Se : Finset {k : ℕ // 0 < k} := S.filter (fun k => Even (d k))
  let So : Finset {k : ℕ // 0 < k} := S.filter (fun k => Odd (d k))
  have heven : mb.1.sum (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) =
      ∑ k ∈ Se, f k := by
    rw [Finsupp.sum_of_support_subset mb.1 (Finset.Subset.refl _)
      (fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))) (fun a _ => by simp)]
    have hsub : mb.1.support.image Subtype.val ⊆ Se := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨a, ha, rfl⟩ := hk
      have hne : mb.1 a ≠ 0 := Finsupp.mem_support_iff.mp ha
      have hbm : bulkMult d a.1 mb = mb.1 a := by
        unfold bulkMult
        rw [dif_pos a.2]
      have hmemS : a.1 ∈ S := hS a.1 (by rw [hbm]; exact hne)
      exact Finset.mem_filter.mpr ⟨hmemS, a.2⟩
    have hse : ∑ k ∈ Se, f k = ∑ k ∈ mb.1.support.image Subtype.val, f k := by
      refine (Finset.sum_subset hsub ?_).symm
      intro k hkSe hknot
      have hkEven : Even (d k) := (Finset.mem_filter.mp hkSe).2
      have hbm : bulkMult d k mb = 0 := by
        unfold bulkMult
        rw [dif_pos hkEven]
        have hnotmem : (⟨k, hkEven⟩ : {a : {n : ℕ // 0 < n} // Even (d a)}) ∉
            mb.1.support := by
          intro hmem
          apply hknot
          rw [Finset.mem_image]
          exact ⟨⟨k, hkEven⟩, hmem, rfl⟩
        exact Finsupp.notMem_support_iff.mp hnotmem
      simp [f, hbm]
    rw [hse]
    have himg : ∑ k ∈ mb.1.support.image Subtype.val, f k =
        ∑ a ∈ mb.1.support, f a.1 := by
      exact Finset.sum_image (f := f)
        (fun a _ b _ hab => Subtype.val_injective hab)
    rw [himg]
    apply Finset.sum_congr rfl
    intro a ha
    have hbm : bulkMult d a.1 mb = mb.1 a := by
      unfold bulkMult
      rw [dif_pos a.2]
    simp only [f, hbm]
    ring
  have hodd : mb.2.sum (fun a => 2 - (d a.1 : ℤ)) =
      ∑ k ∈ So, f k := by
    change ∑ a ∈ mb.2, (2 - (d a.1 : ℤ)) = ∑ k ∈ So, f k
    have hsub : mb.2.image Subtype.val ⊆ So := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨a, ha, rfl⟩ := hk
      have hbm : bulkMult d a.1 mb = 1 := by
        unfold bulkMult
        have hne : ¬ Even (d a.1) := Nat.not_even_iff_odd.mpr a.2
        rw [dif_neg hne, dif_pos a.2]
        simp [ha]
      have hmemS : a.1 ∈ S := hS a.1 (by rw [hbm]; norm_num)
      exact Finset.mem_filter.mpr ⟨hmemS, a.2⟩
    have hso : ∑ k ∈ So, f k = ∑ k ∈ mb.2.image Subtype.val, f k := by
      refine (Finset.sum_subset hsub ?_).symm
      intro k hkSo hknot
      have hkOdd : Odd (d k) := (Finset.mem_filter.mp hkSo).2
      have hbm : bulkMult d k mb = 0 := by
        unfold bulkMult
        have hne : ¬ Even (d k) := Nat.not_even_iff_odd.mpr hkOdd
        rw [dif_neg hne, dif_pos hkOdd]
        have hnotmem : (⟨k, hkOdd⟩ : {a : {n : ℕ // 0 < n} // Odd (d a)}) ∉ mb.2 := by
          intro hmem
          apply hknot
          rw [Finset.mem_image]
          exact ⟨⟨k, hkOdd⟩, hmem, rfl⟩
        simp [hnotmem]
      simp [f, hbm]
    rw [hso]
    have himg : ∑ k ∈ mb.2.image Subtype.val, f k =
        ∑ a ∈ mb.2, f a.1 := by
      exact Finset.sum_image (f := f)
        (fun a _ b _ hab => Subtype.val_injective hab)
    rw [himg]
    apply Finset.sum_congr rfl
    intro a ha
    have hbm : bulkMult d a.1 mb = 1 := by
      unfold bulkMult
      have hne : ¬ Even (d a.1) := Nat.not_even_iff_odd.mpr a.2
      rw [dif_neg hne, dif_pos a.2]
      simp [ha]
    simp only [f, hbm]
    simp
  have hsplit : ∑ k ∈ S, f k = ∑ k ∈ Se, f k + ∑ k ∈ So, f k := by
    have h := Finset.sum_filter_add_sum_filter_not S (fun k => Even (d k)) f
    rw [← h]
    have hfilter : S.filter (fun k => ¬ Even (d k)) = So := by
      ext k
      simp [So, Nat.not_even_iff_odd]
    rw [hfilter]
  simp only [CountableSuperPolynomialAlgebra.monomialBidegree]
  rw [heven, hodd]
  exact hsplit.symm

/-- A coordinate with nonzero multiplicity occurs in the even or odd support. -/
theorem bulkMult_ne_zero_mem
    (d : {a : ℕ // 0 < a} → ℕ)
    (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
    (S : Finset {k : ℕ // 0 < k}) (k : {a : ℕ // 0 < a})
    (hk : bulkMult d k mb ≠ 0) (hnot : k ∉ S) :
    (∃ i ∈ mb.1.support, i.val ∉ S) ∨ (∃ i ∈ mb.2, i.val ∉ S) := by
  unfold bulkMult at hk
  split at hk
  · rename_i ha
    exact .inl ⟨⟨k, ha⟩, Finsupp.mem_support_iff.mpr hk, hnot⟩
  · split at hk
    · rename_i ha
      split at hk
      · rename_i hm
        exact .inr ⟨⟨k, ha⟩, hm, hnot⟩
      · exact (hk rfl).elim
    · exact (hk rfl).elim

end HodgeAtoms
