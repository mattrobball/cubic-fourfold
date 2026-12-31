module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext

public section

namespace HodgeAtoms.BlowupCoefficientRings

/-- Recover the finite exponent vector from a supported even and odd monomial. -/
theorem finiteSlice_exponent_exists {K : Type} [Fintype K]
    (ι : K ↪ {a : ℕ // 0 < a}) (d : {a : ℕ // 0 < a} → ℕ)
    (ν : ({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})
    (he : ∀ a ∈ ν.1.support, a.val ∈ Finset.univ.map ι)
    (ho : ∀ a ∈ ν.2, a.val ∈ Finset.univ.map ι) :
    ∃ n : K →₀ ℕ, (∀ j, Odd (d (ι j)) → n j ≤ 1) ∧
      ((n.mapDomain ι).subtypeDomain (fun j => Even (d j)),
        (n.mapDomain ι).support.subtype (fun j => Odd (d j))) = ν := by
  classical
  let r (a : {a : ℕ // 0 < a}) := if h : Even (d a) then ν.1 ⟨a,h⟩
    else if (⟨a,Nat.not_even_iff_odd.mp h⟩ : {a // Odd (d a)}) ∈ ν.2 then 1 else 0
  let n : K →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => r (ι j))
  have hr (a) : n.mapDomain ι a = r a := by
    by_cases h : a ∈ Set.range ι
    · obtain ⟨j, rfl⟩ := h
      rw [Finsupp.mapDomain_apply_of_injective ι.injective]
      exact Finsupp.equivFunOnFinite_symm_apply_apply _ _
    rw [Finsupp.mapDomain_of_notMem_range n a h]
    have hout : a ∉ Finset.univ.map ι := by
      intro ha
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp ha
      exact h ⟨j,hj⟩
    unfold r
    split
    · exact (not_ne_iff.mp (fun hn => hout (he _ (Finsupp.mem_support_iff.mpr hn)))).symm
    · exact (ite_eq_right (fun hm => hout (ho _ hm))).symm
  refine ⟨n, ?_, Prod.ext ?_ ?_⟩
  · intro j hj
    rw [← Finsupp.mapDomain_apply_of_injective ι.injective, hr]
    simp only [r, dite_eq_right (Nat.not_even_iff_odd.mpr hj)]
    split <;> decide
  · change (n.mapDomain ι).subtypeDomain (fun j => Even (d j)) = ν.1
    ext a
    rw [Finsupp.subtypeDomain_apply, hr]
    simp only [r, dite_eq_left a.property]
  · change (n.mapDomain ι).support.subtype (fun j => Odd (d j)) = ν.2
    ext a
    rw [Finset.mem_subtype, Finsupp.mem_support_iff, hr]
    simp [r, Nat.not_even_iff_odd.mpr a.property]

/-- The coefficient tests in the finite slice series condition separate
elements of the finite-coordinate completion. -/
theorem finiteSlice_series_ext {degA : ℤ} (laur : LaurentGradedCompletionData ℂ 2 degA)
    {M K : Type} [AddCommMonoid M] [Fintype K] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ} (ι : K ↪ {a : ℕ // 0 < a})
    (c : K → ℕ) (hd : ∀ i, d (ι i) = c i) :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (data : ConeBulkCompletionData ℂ laur.carrier laur.grading M degM wt d)
      (x y : coneBulkCompletedAlgebra data),
      x ∈ finiteConeBulkCompletion data (Finset.univ.map ι) →
      y ∈ finiteConeBulkCompletion data (Finset.univ.map ι) →
      (∀ β (n : K →₀ ℕ) z k, (∀ j, Odd (c j) → n j ≤ 1) →
        let m := n.mapDomain ι
        let ν := (m.subtypeDomain (fun j => Even (d j)), m.support.subtype (fun j => Odd (d j)))
        laur.presentation.coefficient z k (coneBulkCoefficient data β ν x) =
          laur.presentation.coefficient z k (coneBulkCoefficient data β ν y)) → x = y := by
  let : CommRing laur.carrier := laur.commRing
  let : Algebra ℂ laur.carrier := laur.algebra
  intro data x y hx hy h
  apply coneBulk_eq_of_laurentCoefficient laur data
  intro β ν z k
  by_cases hout : (∃ a ∈ ν.1.support, a.val ∉ Finset.univ.map ι) ∨
      (∃ a ∈ ν.2, a.val ∉ Finset.univ.map ι)
  · rw [(mem_finiteConeBulkCompletion data _ x).mp hx β ν hout,
        (mem_finiteConeBulkCompletion data _ y).mp hy β ν hout]
  push Not at hout
  obtain ⟨n, hn, rfl⟩ := finiteSlice_exponent_exists ι d ν hout.1 hout.2
  exact h β n z k (fun j hj => hn j ((hd j).symm ▸ hj))

end HodgeAtoms.BlowupCoefficientRings
