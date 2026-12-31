module

public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel.api

public section

open scoped Classical

namespace HodgeAtoms

/-- For a family of coefficients over the exponents of the center whose power of `λ` is bounded by the
powers carried by the letters, only finitely many exponents contribute to a given target exponent. -/
theorem CenterSubstitutionData.finite_support_kappa (D : CenterSubstitutionData.{0})
    (P : D.ZG → (D.B →₀ ℕ) → Prop) (k : ℤ) (hP : ∀ dZ ∉ D.DZc, ∀ e, ¬ P dZ e)
    (hodd : ∀ dZ e, (∃ b, Odd (D.labelDegree b) ∧ 1 < e b) → ¬ P dZ e)
    (horder : ∀ dZ ∈ D.DZc, ∃ c : ℤ, ∀ e, P dZ e →
      k ≤ e.sum (fun b n => (n : ℤ) * D.kOf b) + c)
    (l : D.Lam) (hl : l ∈ D.Eff) (m : D.BW →₀ ℕ) (hm : ∀ j, Odd (D.θW j) → m j ≤ 1) :
    {x : D.ZG × (D.B →₀ ℕ) | D.kappa x.1 x.2 (l, m) ≠ 0 ∧ P x.1 x.2}.Finite := by
  -- the finitely many classes of the center
  have hF : {dZ : D.ZG | dZ ∈ D.DZc ∧ ∃ e, D.kappa dZ e (l, m) ≠ 0}.Finite := by
    refine ((effMonomialCone_pairwise_finite D.hrk D.hEffTop (l, m)).biUnion
      (t := fun y => {dZ | dZ ∈ D.DZc ∧ D.push dZ = y.1}) fun y _ => D.hpushFin y.1).subset ?_
    rintro dZ ⟨hdZ, e, he⟩
    obtain ⟨L, -, hL, hsum, hpush⟩ := D.kappa_ne_zero_exists dZ e (l, m) he
    refine Set.mem_biUnion (x := (D.push dZ, 0)) ⟨mem_effMonomialCone.mpr hpush, _, ?_, hsum⟩
      ⟨hdZ, rfl⟩
    refine AddSubmonoid.list_sum_mem _ fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact (hL x hx).1
  choose! c hc using horder
  -- a power of `t` large enough for all of them
  obtain ⟨v, hv0, hv⟩ : ∃ v : ℤ, 0 ≤ v ∧ ∀ dZ ∈ hF.toFinset, D.rd dZ - k + c dZ ≤ v := by
    obtain ⟨M, hM⟩ := (hF.toFinset.image fun dZ => D.rd dZ - k + c dZ).bddAbove
    exact ⟨max M 0, le_max_right _ _, fun dZ hdZ =>
      (hM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hdZ))).trans (le_max_left _ _)⟩
  have hq : (((l, v), m) : (D.Lam × ℤ) × (D.BW →₀ ℕ)) ∈ D.targetTwist.K ∧
      D.targetTwist.good ((l, v), m) := by
    refine ⟨(D.targetTwist_mem _).mpr ((mem_targetCone _ _ _ _ _).mpr ⟨hl, ?_⟩),
      (D.targetTwist_good _).mpr hm⟩
    exact le_trans (neg_nonpos.mpr (Int.natCast_nonneg _)) hv0
  refine ((D.sourceSet_finite hq.1 hq.2).image fun p => (p.1.1, p.2)).subset ?_
  rintro ⟨dZ, e⟩ ⟨hk, hPe⟩
  have hdZ : dZ ∈ D.DZc := by
    by_contra h
    exact hP dZ h e hPe
  refine ⟨((dZ, v - D.rd dZ + e.sum fun b n => (n : ℤ) * D.kOf b), e), ⟨?_, ?_, ?_⟩, rfl⟩
  · refine (D.sourceTwist_mem _).mpr (mem_ndCone.mpr ⟨hdZ, ?_⟩)
    have h1 := hv dZ (hF.mem_toFinset.mpr ⟨hdZ, e, hk⟩)
    have h2 := hc dZ hdZ e hPe
    dsimp only
    omega
  · refine (D.sourceTwist_good _).mpr fun b hb => ?_
    by_contra h
    exact hodd dZ e ⟨b, hb, not_le.mp h⟩ hPe
  · rw [← D.substitutionKernel_ker, D.substitutionKernel_ker_ite, ite_eq_left]
    · exact hk
    · dsimp only
      omega

end HodgeAtoms
