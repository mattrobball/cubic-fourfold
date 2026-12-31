module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform

public section
namespace HodgeAtoms

/-- A chamber containing the positive shift contains every exponent of the normalized
polynomial if it contains every nonzero mode. -/
theorem divisorModeSum_support (F : Type) [TopologicalSpace F]
    {L : Type} [AddCommGroup L] (C : AddSubmonoid L) (a s : L) (hs : s ∈ C)
    (f : LaurentPolynomial (OrdinaryModeRing F))
    (hout : ∀ n : ℤ, divisorModeSum F f n ≠ 0 → a + n • s ∈ C)
    (j : ℤ) (hj : f.coeff j ≠ 0) : a + (-j) • s ∈ C := by
  obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image f.coeff.support id
    ⟨j, Finsupp.mem_support_iff.mpr hj⟩
  have he : divisorModeSum F f (-k) = f.coeff k := by
    rw [divisorModeSum_eq_coeff_sum, Finset.sum_eq_single_of_mem 0]
    · simp
    · exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k, hk, neg_add_cancel k⟩, le_rfl⟩
    · intro i hi hne
      obtain ⟨hi', hle⟩ := Finset.mem_filter.mp hi
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi'
      have : l ≤ k := hmax l hl
      omega
  have hk' := hout (-k) (he.symm ▸ Finsupp.mem_support_iff.mp hk)
  have hjk : j ≤ k := hmax j (Finsupp.mem_support_iff.mpr hj)
  have hm := C.add_mem hk' (C.nsmul_mem hs (k-j).toNat)
  rw [← natCast_zsmul, Int.toNat_of_nonneg (by omega), add_assoc, ← add_smul,
    show -k + (k-j) = -j by omega] at hm
  exact hm

end HodgeAtoms
