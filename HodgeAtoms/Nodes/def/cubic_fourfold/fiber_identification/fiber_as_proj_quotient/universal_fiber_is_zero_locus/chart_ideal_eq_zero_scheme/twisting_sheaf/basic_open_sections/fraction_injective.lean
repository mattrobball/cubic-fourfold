module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Fractions on `D₊(f)` vanishing at every point vanish in `A_f`

Let `A` be an `ℕ`-graded commutative ring and `f ∈ A_m` with `m > 0`. If a fraction
`a / f ^ r` with `a ∈ A_{n + r m}` maps to zero in the localization `A_x` for every point
`x ∈ D₊(f)` of `Proj A`, then it is zero in `A_f`.

The annihilator of the homogeneous element `a` is a homogeneous ideal. If no power of `f`
kills `a`, then `f` is outside the radical of that annihilator, hence outside some homogeneous
prime `x` containing it; such an `x` is a point of `D₊(f)` where `a / f ^ r` does not vanish.
-/

public section

open DirectSum

namespace HodgeAtoms

@[blueprint "def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.twisting_sheaf.basic_open_sections.fraction_injective"]
theorem proj_fraction_eq_zero_of_forall_localization_eq_zero {A σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℤ) {m : ℕ}
    (hm : 0 < m) {f : A} (hf : f ∈ 𝒜 m) (r : ℕ) (_hnr : 0 ≤ n + r * m) {a : A}
    (ha : a ∈ 𝒜 (n + r * m).toNat)
    (h : ∀ (x : ProjectiveSpectrum 𝒜) (hx : f ∉ x.asHomogeneousIdeal),
      Localization.awayLift (algebraMap A (Localization x.asHomogeneousIdeal.toIdeal.primeCompl))
        f (IsLocalization.map_units (Localization x.asHomogeneousIdeal.toIdeal.primeCompl)
          (⟨f, hx⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl))
        (Localization.mk a ⟨f ^ r, r, rfl⟩) = 0) :
    (Localization.mk a ⟨f ^ r, r, rfl⟩ : Localization.Away f) = 0 := by
  classical
  set j := (n + r * m).toNat
  -- the annihilator of `a`
  let I : Ideal A := LinearMap.ker (LinearMap.mulRight A a)
  have memI : ∀ s, s ∈ I ↔ s * a = 0 := fun s => by simp [I]
  have hI : I.IsHomogeneous 𝒜 := by
    intro i s hs
    rw [memI] at hs ⊢
    have := coe_decompose_mul_of_right_mem_of_le 𝒜 (a := s) (n := i + j) ha (by omega)
    rw [hs, Nat.add_sub_cancel] at this
    simpa using this.symm
  by_contra hc
  have hfI : f ∉ I.radical := by
    rintro ⟨k, hk⟩
    apply hc
    rw [Localization.mk_eq_mk', IsLocalization.mk'_eq_zero_iff]
    exact ⟨⟨f ^ k, k, rfl⟩, (memI _).1 hk⟩
  rw [hI.radical_eq, Submodule.mem_sInf] at hfI
  push Not at hfI
  obtain ⟨J, ⟨hJh, hIJ, hJp⟩, hfJ⟩ := hfI
  have hfirr : f ∈ HomogeneousIdeal.irrelevant 𝒜 := by
    rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
      decompose_of_mem_ne 𝒜 hf hm.ne']
  let x : ProjectiveSpectrum 𝒜 :=
    ⟨⟨J, hJh⟩, hJp, fun hle => hfJ (hle hfirr)⟩
  have hx : f ∉ x.asHomogeneousIdeal := hfJ
  have key := h x hx
  let L := Localization x.asHomogeneousIdeal.toIdeal.primeCompl
  have hspec := IsLocalization.mk'_spec (Localization.Away f) a
    (⟨f ^ r, r, rfl⟩ : Submonoid.powers f)
  rw [← Localization.mk_eq_mk'] at hspec
  have := congrArg (Localization.awayLift (algebraMap A L) f
    (IsLocalization.map_units L (⟨f, hx⟩ : x.asHomogeneousIdeal.toIdeal.primeCompl))) hspec
  rw [map_mul, key, zero_mul, Localization.awayLift, IsLocalization.Away.lift_eq] at this
  obtain ⟨⟨s, hs⟩, hsa⟩ := (IsLocalization.map_eq_zero_iff
    x.asHomogeneousIdeal.toIdeal.primeCompl L a).1 this.symm
  exact hs (hIJ ((memI s).2 hsa))

end HodgeAtoms
