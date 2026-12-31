module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.regular_is_normal.regular_local_ring_normal_domain.regular_local_ring_is_ufd
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# A regular generator for an ideal with height-one associated primes

The arbitrary-ideal principality argument of Stacks 0AGB and 0BXH is isolated
in the ordered child below. Regular-local factoriality is reused from its
existing provider, whose domain and height-one-prime children remain pending.
The target proves the unit-ideal case and the nonvanishing of a generator.
-/

@[expose] public section

namespace HodgeAtoms

universe u

/-- The local factorial-domain ideal argument, including the unit ideal.
This remains a proof obligation; height-one prime principality alone does not
establish principality for an arbitrary ideal with the stated associated primes. -/
@[blueprint "ROOT.nonempty.general_nonrational.connected_center_reduction.codimension_one_blowup_isomorphism.effective_cartier.regular_local_ideal_regular_generator.height_one_associated_primes_principal"]
theorem heightOneAssociatedPrimes_principal (R : Type u) [CommRing R]
    [IsNoetherianRing R] [IsDomain R] [UniqueFactorizationMonoid R] (J : Ideal R)
    (hJ : ∀ q ∈ Submodule.associatedPrimes (⊥ : Submodule R (R ⧸ J)),
      Ideal.height q = 1) :
    ∃ f : R, J = Ideal.span ({f} : Set R) := by
  classical
  let strongNorm : StrongNormalizationMonoid R :=
    UniqueFactorizationMonoid.strongNormalizationMonoid
  let norm : NormalizationMonoid R := strongNorm.toNormalizationMonoid
  let gcdData : NormalizedGCDMonoid R :=
    @UniqueFactorizationMonoid.toNormalizedGCDMonoid R _ _ norm
  by_cases hJbot : J = ⊥
  · exact ⟨0, by simp [hJbot]⟩
  have hfg : J.FG := IsNoetherian.noetherian J
  obtain ⟨s, hs⟩ := hfg
  let f : R := @Finset.gcd R R _ gcdData s id
  have hsub : J ≤ Ideal.span ({f} : Set R) := by
    rw [← hs]
    apply Ideal.span_le.mpr
    intro x hx
    apply Ideal.mem_span_singleton.mpr
    exact @Finset.gcd_dvd R R _ gcdData s id x (by simpa using hx)
  have hf0 : f ≠ 0 := by
    intro hf
    apply hJbot
    apply le_antisymm
    · simpa [hf] using hsub
    · exact bot_le
  let K : Ideal R := J.colon (Ideal.span ({f} : Set R))
  have hfactor : Ideal.span ({f} : Set R) * K = J := by
    apply le_antisymm
    · rw [Ideal.span_singleton_mul_le_iff]
      intro y hy
      change y ∈ J.colon (Ideal.span ({f} : Set R)) at hy
      simpa [mul_comm] using (Ideal.mem_colon_span_singleton.mp hy)
    · rw [Ideal.le_span_singleton_mul_iff]
      intro x hx
      have hxdiv : f ∣ x := Ideal.mem_span_singleton.mp (hsub hx)
      rcases hxdiv with ⟨y, hy⟩
      refine ⟨y, ?_, hy.symm⟩
      change y ∈ J.colon (Ideal.span ({f} : Set R))
      rw [Ideal.mem_colon_span_singleton]
      simpa [hy, mul_comm] using hx
  by_cases hKtop : K = ⊤
  · refine ⟨f, ?_⟩
    simpa [hKtop] using hfactor.symm
  have hnontriv : Nontrivial (R ⧸ K) := Ideal.Quotient.nontrivial_iff.mpr hKtop
  obtain ⟨q, hq⟩ := @associatedPrimes.nonempty R _ (R ⧸ K) _ _ _ hnontriv
  let m : R ⧸ K →ₗ[R] R ⧸ J :=
    K.mapQ J (LinearMap.mul R R f) (by
      intro x hx
      change x ∈ J.colon (Ideal.span ({f} : Set R)) at hx
      have hx' := Ideal.mem_colon_span_singleton.mp hx
      simpa [mul_comm] using hx')
  have hcomap : Submodule.comap (LinearMap.mul R R f) J = K := by
    ext x
    change f * x ∈ J ↔ x ∈ J.colon (Ideal.span ({f} : Set R))
    rw [Ideal.mem_colon_span_singleton]
    simp [mul_comm]
  have hmker : LinearMap.ker m = ⊥ := by
    rw [Submodule.ker_mapQ, hcomap]
    simp
  have hminj : Function.Injective m := LinearMap.ker_eq_bot.mp hmker
  have hqK : K ≤ q := by
    have hqa : IsAssociatedPrime q (R ⧸ K) := AssociatedPrimes.mem_iff.mp hq
    rcases isAssociatedPrime_iff.mp hqa with ⟨_, x, rfl⟩
    intro a ha
    rw [Submodule.mem_colon_singleton]
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective R K x
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.mkₐ_eq_mk,
      ← map_mul, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact K.mul_mem_right y ha
  have hqJ : q ∈ associatedPrimes R (R ⧸ J) :=
    associatedPrimes.subset_of_injective hminj hq
  have hqprime : q.IsPrime := (AssociatedPrimes.mem_iff.mp hq).1
  have hqheight : q.height = 1 := hJ q hqJ
  have hprincipal : Submodule.IsPrincipal q :=
    @UniqueFactorizationMonoid.isPrincipal_of_height_eq_one R _ _ _ q hqprime hqheight
  obtain ⟨π, hπspan⟩ := hprincipal
  have hqspan : q = Ideal.span ({π} : Set R) := by
    simpa using hπspan
  have hπnotunit : ¬ IsUnit π := by
    intro hπunit
    apply hqprime.ne_top
    rw [hqspan, Ideal.span_singleton_eq_top.mpr hπunit]
  have hπfdiv : f * π ∣ f := by
    apply @Finset.dvd_gcd R R _ gcdData s id (f * π)
    intro x hx
    have hxJ : x ∈ J := hs ▸ Ideal.subset_span hx
    have hxdiv : f ∣ x := Ideal.mem_span_singleton.mp (hsub hxJ)
    rcases hxdiv with ⟨y, hy⟩
    have hyK : y ∈ K := by
      change y ∈ J.colon (Ideal.span ({f} : Set R))
      rw [Ideal.mem_colon_span_singleton]
      simpa [hy, mul_comm] using hxJ
    have hyq : y ∈ q := hqK hyK
    have hπdiv : π ∣ y := Ideal.mem_span_singleton.mp (hqspan ▸ hyq)
    rcases hπdiv with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    calc
      x = f * y := hy
      _ = f * (π * z) := by rw [hz]
      _ = (f * π) * z := by ac_rfl
  have hπdvdone : π ∣ 1 := by
    apply (mul_dvd_mul_iff_left hf0).mp
    simpa using hπfdiv
  exact (hπnotunit (isUnit_of_dvd_one hπdvdone)).elim

/-- An ideal of a regular local ring with only height-one associated primes
is generated by a regular element. No properness assumption is imposed. -/
@[blueprint "ROOT.nonempty.general_nonrational.connected_center_reduction.codimension_one_blowup_isomorphism.effective_cartier.regular_local_ideal_regular_generator"]
theorem regularLocalIdeal_regularGenerator (R : Type u) [CommRing R]
    [IsRegularLocalRing R] (J : Ideal R)
    (hJ : ∀ q ∈ Submodule.associatedPrimes (⊥ : Submodule R (R ⧸ J)),
      Ideal.height q = 1) :
    ∃ f : R, J = Ideal.span ({f} : Set R) ∧ IsRegular f := by
  by_cases htop : J = ⊤
  · exact ⟨1, htop.trans Ideal.span_singleton_one.symm, isRegular_one⟩
  obtain ⟨hdomain, hufd⟩ := regularLocalRing_isUFD R
  let : IsDomain R := hdomain
  let : UniqueFactorizationMonoid R := hufd
  have hbot : J ≠ ⊥ := by
    intro hzero
    subst J
    have hass : (⊥ : Ideal R) ∈
        Submodule.associatedPrimes (⊥ : Submodule R (R ⧸ (⊥ : Ideal R))) :=
      (isAssociatedPrime_iff_exists_injective_linearMap
        (⊥ : Ideal R) (R ⧸ (⊥ : Ideal R))).2
        ⟨inferInstance, LinearMap.id, Function.injective_id⟩
    have hheight := hJ ⊥ hass
    simp only [Ideal.height_bot, zero_ne_one] at hheight
  obtain ⟨f, hf⟩ := heightOneAssociatedPrimes_principal R J hJ
  refine ⟨f, hf, IsRegular.of_ne_zero ?_⟩
  intro hzero
  exact hbot (hf.trans (Ideal.span_singleton_eq_bot.mpr hzero))

end HodgeAtoms
