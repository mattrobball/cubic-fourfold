module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace TopCat AlgebraicGeometry

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.fraction_surjective.local_basic_fraction"]
theorem localBasicFraction
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℤ) {f : A} {m : ℕ}
    (hm : 0 < m) (hf : f ∈ 𝒜 m)
    (s : (Proj.twistingSheaf 𝒜 n).val.obj
      (op (ProjectiveSpectrum.basicOpen 𝒜 f)))
    (x : ProjectiveSpectrum.basicOpen 𝒜 f) :
    ∃ (e : ℕ), 0 < e ∧ 0 ≤ n + e ∧ ∃ (h b : A),
      h ∈ 𝒜 e ∧ b ∈ 𝒜 (Int.toNat (n + e)) ∧
      h ∉ x.1.asHomogeneousIdeal ∧
      ∃ (hsub : ProjectiveSpectrum.basicOpen 𝒜 h ≤ ProjectiveSpectrum.basicOpen 𝒜 f),
        ∀ y : ProjectiveSpectrum.basicOpen 𝒜 h,
          s.1 ⟨y.1, hsub y.2⟩ =
            Localization.mk b ⟨h, ProjectiveSpectrum.mem_basicOpen 𝒜 h y.1 |>.1 y.2⟩ := by
  classical
  obtain ⟨V, hxV, iV, hlocal⟩ := s.2 x
  obtain ⟨i, j, hij, ⟨b, hb⟩, ⟨t, ht⟩, htn, hEq⟩ := hlocal
  obtain ⟨w, ⟨a, rfl⟩, hxw, haw⟩ :=
    (ProjectiveSpectrum.isTopologicalBasis_basic_opens 𝒜).exists_subset_of_mem_open
      hxV V.isOpen
  have hax : a ∉ x.1.asHomogeneousIdeal :=
    (ProjectiveSpectrum.mem_basicOpen 𝒜 a x.1).1 hxw
  obtain ⟨d, hd⟩ : ∃ d : ℕ, GradedRing.proj 𝒜 d a ∉ x.1.asHomogeneousIdeal := by
    by_contra! h
    apply hax
    rw [← DirectSum.sum_support_decompose 𝒜 a]
    exact x.1.asHomogeneousIdeal.toIdeal.sum_mem fun k hk => h k
  let g : A := GradedRing.proj 𝒜 d a
  have hg : g ∈ 𝒜 d := SetLike.coe_mem _
  have hgd : ProjectiveSpectrum.basicOpen 𝒜 g ≤ ProjectiveSpectrum.basicOpen 𝒜 a := by
    rw [ProjectiveSpectrum.basicOpen_eq_union_of_projection 𝒜 a]
    change ProjectiveSpectrum.basicOpen 𝒜 g ≤
      ⨆ k : ℕ, ProjectiveSpectrum.basicOpen 𝒜 (GradedRing.proj 𝒜 k a)
    exact le_iSup_of_le d (by rfl)
  have hgV : ∀ z : ProjectiveSpectrum.basicOpen 𝒜 g, z.1 ∈ V :=
    fun z => haw (hgd z.2)
  let e : ℕ := i + d + m
  let H : A := t * g * f
  let c : A := b * g * f
  have he_pos : 0 < e := by dsimp [e]; omega
  have hne : 0 ≤ n + e := by dsimp [e]; omega
  have hH : H ∈ 𝒜 e := by
    dsimp [H, e]
    exact SetLike.mul_mem_graded (SetLike.mul_mem_graded ht hg) hf
  have hcmem : c ∈ 𝒜 (Int.toNat (n + e)) := by
    have htmp : b * g * f ∈ 𝒜 (j + d + m) :=
      SetLike.mul_mem_graded (SetLike.mul_mem_graded hb hg) hf
    have hdeg : Int.toNat (n + (i + d + m : ℕ)) = j + d + m := by omega
    simpa only [c, e, hdeg] using htmp
  have hHx : H ∉ x.1.asHomogeneousIdeal := by
    dsimp [H]
    exact x.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem
      (x.1.asHomogeneousIdeal.toIdeal.primeCompl.mul_mem (htn ⟨x.1, hxV⟩) hd) x.2
  refine ⟨e, he_pos, hne, H, c, hH, hcmem, hHx, ?_⟩
  refine ⟨?_, ?_⟩
  · intro y hy
    rw [ProjectiveSpectrum.mem_basicOpen] at hy ⊢
    intro hfmem
    apply hy
    dsimp [H]
    have htmp : f * (t * g) ∈ y.asHomogeneousIdeal.toIdeal :=
      y.asHomogeneousIdeal.toIdeal.mul_mem_right (t * g) hfmem
    simpa [mul_assoc, mul_comm, mul_left_comm] using htmp
  · intro y
    have hyH : H ∉ y.1.asHomogeneousIdeal :=
      (ProjectiveSpectrum.mem_basicOpen 𝒜 H y.1).1 y.2
    have hyG : g ∉ y.1.asHomogeneousIdeal := by
      intro hgmem
      apply hyH
      dsimp [H]
      exact y.1.asHomogeneousIdeal.toIdeal.mul_mem_right f
        (y.1.asHomogeneousIdeal.toIdeal.mul_mem_left t hgmem)
    have hyF : f ∉ y.1.asHomogeneousIdeal := by
      intro hfmem
      apply hyH
      dsimp [H]
      have htmp : f * (t * g) ∈ y.1.asHomogeneousIdeal.toIdeal :=
        y.1.asHomogeneousIdeal.toIdeal.mul_mem_right (t * g) hfmem
      simpa [mul_assoc, mul_comm, mul_left_comm] using htmp
    let z : ProjectiveSpectrum.basicOpen 𝒜 g :=
      ⟨y.1, (ProjectiveSpectrum.mem_basicOpen 𝒜 g y.1).2 hyG⟩
    have hzV : z.1 ∈ V := hgV z
    let v : V := ⟨z.1, hzV⟩
    have htY : t ∉ y.1.asHomogeneousIdeal := htn v
    have hEqY := hEq v
    change s.1 (iV v) = Localization.mk b ⟨t, htY⟩ at hEqY
    change s.1 (iV v) = Localization.mk c ⟨H, by simpa using hyH⟩
    rw [hEqY]
    rw [Localization.mk_eq_mk_iff, Localization.r_eq_r']
    simp only [Localization.r', Subtype.exists, exists_prop, Con.rel_mk]
    refine ⟨1, Submonoid.one_mem _, ?_⟩
    dsimp [H, c]
    ring

end HodgeAtoms

end
