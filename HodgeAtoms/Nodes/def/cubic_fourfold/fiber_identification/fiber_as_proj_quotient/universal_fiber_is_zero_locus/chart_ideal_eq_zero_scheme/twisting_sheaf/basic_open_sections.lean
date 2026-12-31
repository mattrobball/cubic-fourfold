module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.degree_n_localization
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.fraction_injective
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.fraction_surjective

/-!
# Sections of the local-fraction sheaf over `D₊(f)` are the degree-`n` fractions of `A_f`

Let `A` be an `ℕ`-graded commutative ring, `n : ℤ`, `F_n` the degree-`n` local-fraction sheaf
on `Proj A`, and `f ∈ A_m` with `m > 0`. Sending `c ∈ (A_f)_n` to the section `x ↦ λ_x(c)`,
where `λ_x : A_f → A_x` is the canonical map, is a bijection `Φ_f : (A_f)_n → F_n(D₊(f))`.
It is linear over `ψ_f = Proj.awayToSection : (A_f)_0 → 𝒪(D₊(f))`, and it is compatible with
restriction to `D₊(fg)` along the canonical map `κ : A_f → A_{fg}`.

Well-definedness is the local form `a / f ^ r` on all of `D₊(f)`; injectivity is
`proj_fraction_eq_zero_of_forall_localization_eq_zero`, surjectivity is
`proj_localFractions_basicOpen_eq_fraction`; linearity and restriction hold because the maps
`λ_x` are ring maps out of a localization.
-/

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false in
/-- For `f ∈ A_m`, `m > 0`, the maps `Φ_f : (A_f)_n → F_n(D₊(f))`, `c ↦ (x ↦ λ_x(c))`, are
bijections, satisfy `Φ_f(e • c) = ψ_f(e) • Φ_f(c)`, and restrict to `D₊(fg)` as
`Φ_{fg} ∘ κ`, with `κ : A_f → A_{fg}` the canonical map sending `(A_f)_n` into `(A_{fg})_n`. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections"]
theorem projLocalFractions_basicOpen_sections
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℤ) :
    ∃ Φ : ∀ (f : A) (m : ℕ) (hf : f ∈ 𝒜 m) (hm : 0 < m),
        degreeNLocalization 𝒜 hf hm n → Γ(Proj.twistingSheaf 𝒜 n, Proj.basicOpen 𝒜 f),
      -- (1) `Φ_f(c)` is the section `x ↦ λ_x(c)`, and `Φ_f` is a bijection
      (∀ (f : A) (m : ℕ) (hf : f ∈ 𝒜 m) (hm : 0 < m) (c : degreeNLocalization 𝒜 hf hm n)
          (x : Proj.basicOpen 𝒜 f),
        (Φ f m hf hm c).1 x = Localization.awayLift
          (algebraMap A (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)) f
          (IsLocalization.map_units (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
            (⟨f, x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl)) c.1) ∧
      (∀ (f : A) (m : ℕ) (hf : f ∈ 𝒜 m) (hm : 0 < m), Function.Bijective (Φ f m hf hm)) ∧
      -- (2) `Φ_f(e • c) = ψ_f(e) • Φ_f(c)`
      (∀ (f : A) (m : ℕ) (hf : f ∈ 𝒜 m) (hm : 0 < m) (e : HomogeneousLocalization.Away 𝒜 f)
          (c : degreeNLocalization 𝒜 hf hm n),
        Φ f m hf hm (e • c) = (Proj.awayToSection 𝒜 f).hom e • Φ f m hf hm c) ∧
      -- (3) `κ` maps `(A_f)_n` into `(A_{fg})_n` and `Φ_f(c)|_{D₊(fg)} = Φ_{fg}(κ(c))`
      (∀ (f : A) (m : ℕ) (hf : f ∈ 𝒜 m) (hm : 0 < m) (g : A) (k : ℕ) (hg : g ∈ 𝒜 k)
          (hk : 0 < k) (c : degreeNLocalization 𝒜 hf hm n),
        ∃ hκ : IsLocalization.Away.awayToAwayRight (S := Localization.Away f)
            (P := Localization.Away (f * g)) f g c.1 ∈
            degreeNLocalization 𝒜 (SetLike.mul_mem_graded hf hg) (by omega) n,
          (Proj.twistingSheaf 𝒜 n).presheaf.map
              (homOfLE (Proj.basicOpen_mono 𝒜 f (f * g) (dvd_mul_right f g))).op
              (Φ f m hf hm c) =
            Φ (f * g) (m + k) (SetLike.mul_mem_graded hf hg) (by omega) ⟨_, hκ⟩) := by
  classical
  -- the canonical map `A_g → A_y` on a fraction `a / g ^ r`
  have hlift : ∀ (g : A) (y : ProjectiveSpectrum 𝒜) (hg : g ∉ y.asHomogeneousIdeal) (a : A)
      (r : ℕ), Localization.awayLift
        (algebraMap A (Localization y.asHomogeneousIdeal.toIdeal.primeCompl)) g
        (IsLocalization.map_units (Localization y.asHomogeneousIdeal.toIdeal.primeCompl)
          (⟨g, hg⟩ : y.asHomogeneousIdeal.toIdeal.primeCompl))
        (Localization.mk a ⟨g ^ r, r, rfl⟩) =
      Localization.mk a (⟨g ^ r, fun hgr => hg (y.isPrime.mem_of_pow_mem _ hgr)⟩ :
        y.asHomogeneousIdeal.toIdeal.primeCompl) := by
    intro g y hg a r
    rw [Localization.mk_eq_mk' (M := y.asHomogeneousIdeal.toIdeal.primeCompl),
      IsLocalization.eq_mk'_iff_mul_eq]
    have hspec := IsLocalization.mk'_spec (Localization.Away g) a
      (⟨g ^ r, r, rfl⟩ : Submonoid.powers g)
    rw [← Localization.mk_eq_mk'] at hspec
    have := congrArg (Localization.awayLift
      (algebraMap A (Localization y.asHomogeneousIdeal.toIdeal.primeCompl)) g
      (IsLocalization.map_units (Localization y.asHomogeneousIdeal.toIdeal.primeCompl)
        (⟨g, hg⟩ : y.asHomogeneousIdeal.toIdeal.primeCompl))) hspec
    rw [map_mul] at this
    simpa only [Localization.awayLift, IsLocalization.Away.lift_eq] using this
  -- (1, well defined) on `D₊(f)` the function `x ↦ λ_x(a / f ^ r)` is the local fraction
  -- `a / f ^ r` with `f ^ r ∈ A_{rm}` and `a ∈ A_{n + rm}`
  have hsec : ∀ (f : A) (m : ℕ) (hf : f ∈ 𝒜 m) (hm : 0 < m)
      (c : degreeNLocalization 𝒜 hf hm n),
      ∃ s : Γ(Proj.twistingSheaf 𝒜 n, Proj.basicOpen 𝒜 f), ∀ x : Proj.basicOpen 𝒜 f,
        s.1 x = Localization.awayLift
          (algebraMap A (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)) f
          (IsLocalization.map_units (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
            (⟨f, x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl)) c.1 := by
    intro f m hf hm c
    obtain ⟨r, d, hd, a, ha, hc⟩ := c.2
    refine ⟨⟨fun x => Localization.awayLift
      (algebraMap A (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)) f
      (IsLocalization.map_units (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
        (⟨f, x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl)) c.1,
      fun x => ⟨Proj.basicOpen 𝒜 f, x.2, 𝟙 _, r * m, d, by rw [hd, add_comm], ⟨a, ha⟩,
        ⟨f ^ r, SetLike.pow_mem_graded r hf⟩, fun y hy => y.2 (y.1.isPrime.mem_of_pow_mem _ hy),
        fun y => ?_⟩⟩, fun x => rfl⟩
    change Localization.awayLift _ f _ c.1 = _
    rw [hc, hlift f y.1 y.2]
  choose Φ hΦ using hsec
  refine ⟨Φ, hΦ, fun f m hf hm => ⟨fun c c' hcc => ?_, fun s => ?_⟩,
    fun f m hf hm e c => ?_, fun f m hf hm g k hg hk c => ?_⟩
  · -- (1, injective) `c - c'` is a degree-`n` fraction vanishing at every point of `D₊(f)`
    obtain ⟨r, d, hd, a, ha, hc⟩ := sub_mem c.2 c'.2
    have hdm : n + (r : ℤ) * m = d := by rw [hd]; push_cast; ring
    have key := proj_fraction_eq_zero_of_forall_localization_eq_zero 𝒜 n hm hf r
      (hdm ▸ Int.natCast_nonneg d) (a := a) (by rwa [hdm, Int.toNat_natCast]) ?_
    · apply Subtype.ext
      rw [← sub_eq_zero, hc]
      exact key
    · intro y hy
      rw [← hc, map_sub, sub_eq_zero]
      have h := congrArg (fun s => s.1 ⟨y, hy⟩) hcc
      simp only [hΦ] at h
      exact h
  · -- (1, surjective) every section over `D₊(f)` is a fraction `a / f ^ r`
    obtain ⟨r, hnr, a, ha, hs⟩ := proj_localFractions_basicOpen_eq_fraction 𝒜 n hm hf s
    refine ⟨⟨Localization.mk a ⟨f ^ r, r, rfl⟩, r, (n + r * m).toNat, ?_, a, ha, rfl⟩, ?_⟩
    · rw [Int.toNat_of_nonneg hnr]
      push_cast
      ring
    · apply Subtype.ext
      funext x
      rw [hΦ]
      exact (hs x).symm
  · -- (2) `λ_x` is a ring map and `ψ_f(e)(x) = λ_x(e)`
    apply Subtype.ext
    funext x
    change _ = (((Proj.awayToSection 𝒜 f).hom e).1 x).val * (Φ f m hf hm c).1 x
    rw [hΦ, hΦ, Submodule.coe_smul, Algebra.smul_def, map_mul]
    congr 1
    erw [ProjectiveSpectrum.Proj.awayToSection_apply]
    rw [HomogeneousLocalization.algebraMap_apply]
    refine DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers f) ?_) e.val
    ext a
    simp [Localization.awayLift]
  · -- (3) `κ(a / f ^ r) = (a g ^ r) / (f g) ^ r`, and `λ^{fg}_x ∘ κ = λ^f_x`
    have hκ : IsLocalization.Away.awayToAwayRight (S := Localization.Away f)
        (P := Localization.Away (f * g)) f g c.1 ∈
        degreeNLocalization 𝒜 (SetLike.mul_mem_graded hf hg) (by omega) n := by
      obtain ⟨r, d, hd, a, ha, hc⟩ := c.2
      refine ⟨r, d + r * k, ?_, a * g ^ r, ?_, ?_⟩
      · rw [Nat.cast_add, hd]
        push_cast
        ring
      · simpa [smul_eq_mul] using SetLike.mul_mem_graded ha (SetLike.pow_mem_graded r hg)
      · rw [hc, Localization.mk_eq_mk', Localization.mk_eq_mk',
          IsLocalization.eq_mk'_iff_mul_eq]
        have hspec := IsLocalization.mk'_spec (Localization.Away f) a
          (⟨f ^ r, r, rfl⟩ : Submonoid.powers f)
        have := congrArg (IsLocalization.Away.awayToAwayRight (S := Localization.Away f)
          (P := Localization.Away (f * g)) f g) hspec
        rw [map_mul, IsLocalization.Away.awayToAwayRight_eq,
          IsLocalization.Away.awayToAwayRight_eq] at this
        simp only [mul_pow, map_mul, ← mul_assoc, this]
    refine ⟨hκ, ?_⟩
    apply Subtype.ext
    funext x
    have hfx : f ∉ x.1.asHomogeneousIdeal := fun h => x.2 (Ideal.mul_mem_right _ _ h)
    change (Φ f m hf hm c).1 ⟨x.1, hfx⟩ = (Φ (f * g) (m + k) _ _ ⟨_, hκ⟩).1 x
    rw [hΦ, hΦ]
    refine (DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers f)
      (j := (Localization.awayLift
        (algebraMap A (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)) (f * g)
        (IsLocalization.map_units (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
          (⟨f * g, x.2⟩ : x.1.asHomogeneousIdeal.toIdeal.primeCompl))).comp
        (IsLocalization.Away.awayToAwayRight (S := Localization.Away f)
          (P := Localization.Away (f * g)) f g)) ?_) c.1).symm
    ext a
    simp [Localization.awayLift, IsLocalization.Away.lift_eq,
      IsLocalization.Away.awayToAwayRight_eq]

end HodgeAtoms

end
