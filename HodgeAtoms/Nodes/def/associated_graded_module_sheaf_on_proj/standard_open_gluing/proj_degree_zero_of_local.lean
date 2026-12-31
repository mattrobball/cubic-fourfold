module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.degree_zero_module_localization
public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_restriction_public.standardHomogeneous_mem_integer

import Mathlib.RingTheory.GradedAlgebra.Radical
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.degree_zero_module_localization.api
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_restriction.proj_open_inclusion_denominator_unit

public section

noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Degree zero in a homogeneous localization can be tested on a standard-open cover. -/
@[blueprint "proj_degree_zero_of_local"]
theorem projDegreeZeroOfLocal
    {M : Type} [AddCommGroup M] [Module R M]
    [Module ℂ M] [IsScalarTower ℂ R M]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    (h : R) (n : ℕ) (hh : h ∈ 𝒜 n) (hn : 0 < n)
    {ι : Type} (g : ι → R) (m : ι → ℕ)
    (hg : ∀ i, g i ∈ 𝒜 (m i)) (hm : ∀ i, 0 < m i)
    (hsub : ∀ i, Proj.basicOpen 𝒜 (g i) ≤ Proj.basicOpen 𝒜 h)
    (hcov : Proj.basicOpen 𝒜 h ≤ ⨆ i, Proj.basicOpen 𝒜 (g i))
    (t : LocalizedModule.Away h M)
    (ht : ∀ i (hi : ∀ u : Submonoid.powers h, IsUnit (algebraMap R
        (Module.End R (LocalizedModule.Away (g i) M)) u)),
      IsLocalizedModule.lift (Submonoid.powers h)
        (LocalizedModule.mkLinearMap (Submonoid.powers h) M)
        (LocalizedModule.mkLinearMap (Submonoid.powers (g i)) M) hi t ∈
        associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓜
          ⟨(m i : ℤ), by exact_mod_cast hm i⟩
          ⟨g i, standardHomogeneous_mem_integer (m i) (g i) (hg i)⟩) :
    t ∈ associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓜
        ⟨(n : ℤ), by exact_mod_cast hn⟩
        ⟨h, standardHomogeneous_mem_integer n h hh⟩ := by
  classical
  have hhℤ : h ∈ 𝒜ℤ (n : ℤ) := standardHomogeneous_mem_integer n h hh
  have hgℤ : ∀ i, g i ∈ 𝒜ℤ (m i : ℤ) := fun i => standardHomogeneous_mem_integer (m i) (g i) (hg i)
  have hmem_deg0 : ∀ (i : ι) (z : LocalizedModule.Away (g i) M),
      z ∈ associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓜
        ⟨(m i : ℤ), by exact_mod_cast hm i⟩ ⟨g i, hgℤ i⟩ →
      ∃ (r : ℕ) (y : M), y ∈ 𝓜 (r • (m i : ℤ)) ∧
        z = LocalizedModule.mk y (⟨g i ^ r, r, rfl⟩ : Submonoid.powers (g i)) := by
    intro i z hz
    rw [mem_associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization_iff] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨r, y, hy, _, rfl⟩ := hw
      exact ⟨r, y, hy, rfl⟩
    | zero =>
      refine ⟨0, 0, by simp, ?_⟩
      exact (LocalizedModule.zero_mk (S := Submonoid.powers (g i))
        (⟨g i ^ 0, 0, rfl⟩ : Submonoid.powers (g i))).symm
    | add w₁ w₂ _ _ hw₁ hw₂ =>
      obtain ⟨r₁, y₁, hy₁, rfl⟩ := hw₁
      obtain ⟨r₂, y₂, hy₂, rfl⟩ := hw₂
      refine ⟨r₁ + r₂, g i ^ r₂ • y₁ + g i ^ r₁ • y₂, ?_, ?_⟩
      · have h1 : g i ^ r₂ • y₁ ∈ 𝓜 ((r₁ + r₂) • (m i : ℤ)) := by
          rw [add_smul, add_comm]
          exact SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded r₂ (hgℤ i)) hy₁
        have h2 : g i ^ r₁ • y₂ ∈ 𝓜 ((r₁ + r₂) • (m i : ℤ)) := by
          rw [add_smul]
          exact SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded r₁ (hgℤ i)) hy₂
        exact (𝓜 _).add_mem h1 h2
      · rw [LocalizedModule.mk_add_mk]
        have hmul : (⟨g i ^ r₁, r₁, rfl⟩ : Submonoid.powers (g i)) *
            ⟨g i ^ r₂, r₂, rfl⟩ = ⟨g i ^ (r₁ + r₂), r₁ + r₂, rfl⟩ := by
          ext; simp [pow_add]
        rw [hmul]
        rfl
    | smul a w _ hw =>
      obtain ⟨r, y, hy, rfl⟩ := hw
      obtain ⟨s, c, hc, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜ℤ (hgℤ i) a
      refine ⟨s + r, c • y, ?_, ?_⟩
      · rw [add_smul]
        exact SetLike.GradedSMul.smul_mem hc hy
      · change @SMul.smul _ _ (LocalizedModule.moduleOfIsLocalization
          (S := Submonoid.powers (g i)) (M := M) (T := Localization (Submonoid.powers (g i)))).toSMul
          (algebraMap (HomogeneousLocalization.Away 𝒜ℤ (g i))
            (Localization (Submonoid.powers (g i)))
            (HomogeneousLocalization.Away.mk 𝒜ℤ (hgℤ i) s c hc))
          (LocalizedModule.mk y (⟨g i ^ r, r, rfl⟩ : Submonoid.powers (g i))) = _
        rw [HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.Away.val_mk,
          Localization.mk_eq_mk'_apply]
        have hsmul := LocalizedModule.mk'_smul_mk (T := Localization (Submonoid.powers (g i)))
          c y (⟨g i ^ s, s, rfl⟩ : Submonoid.powers (g i))
          (⟨g i ^ r, r, rfl⟩ : Submonoid.powers (g i))
        have hmul : (⟨g i ^ s, s, rfl⟩ : Submonoid.powers (g i)) *
            ⟨g i ^ r, r, rfl⟩ = ⟨g i ^ (s + r), s + r, rfl⟩ := by
          ext; simp [pow_add]
        rw [hmul] at hsmul
        exact hsmul
  induction t using LocalizedModule.induction_on with
  | h x s =>
    obtain ⟨_, k, rfl⟩ := s
    set S : Finset ℤ := (DirectSum.decompose 𝓜 x).support
    have hx_sum : (∑ d ∈ S, (DirectSum.decompose 𝓜 x d : M)) = x :=
      DirectSum.sum_support_decompose 𝓜 x
    have hjoint_inj : ∀ (w : M),
        (∀ i : ι, LocalizedModule.mk w (1 : Submonoid.powers (g i)) = 0) →
        LocalizedModule.mk w (⟨h ^ k, k, rfl⟩ : Submonoid.powers h) = 0 := by
      intro w hw
      have he : ∀ i : ι, ∃ e : ℕ, (g i) ^ e • w = 0 := by
        intro i
        have h0 := hw i
        rw [← LocalizedModule.zero_mk (S := Submonoid.powers (g i)) (1 : Submonoid.powers (g i)),
          LocalizedModule.mk_eq] at h0
        obtain ⟨⟨_, e, rfl⟩, heq⟩ := h0
        exact ⟨e, by simpa [Submonoid.smul_def] using heq⟩
      let J : Ideal R :=
        { carrier := {r : R | r • w = 0}
          add_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq] at ha hb ⊢
            rw [add_smul, ha, hb, add_zero]
          zero_mem' := by simp
          smul_mem' := fun c {a} ha => by
            simp only [Set.mem_ofPred_eq, smul_eq_mul] at ha ⊢
            rw [mul_smul, ha, smul_zero] }
      have hh_rad : h ∈ J.radical := by
        rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
        rintro p ⟨hJp, hp_prime⟩
        by_contra hhp
        have hprime : (p.homogeneousCore 𝒜).toIdeal.IsPrime := hp_prime.homogeneousCore
        have hhq : h ∉ (p.homogeneousCore 𝒜).toIdeal := fun hmem =>
          hhp (Ideal.toIdeal_homogeneousCore_le 𝒜 _ hmem)
        have hirr : ¬ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ (p.homogeneousCore 𝒜).toIdeal := by
          intro hle
          apply hhq
          apply hle
          show h ∈ HomogeneousIdeal.irrelevant 𝒜
          rw [HomogeneousIdeal.mem_irrelevant_iff]
          rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hh (Nat.pos_iff_ne_zero.mp hn)]
        let xpt : Proj 𝒜 := ⟨p.homogeneousCore 𝒜, hprime, hirr⟩
        have hx_mem : xpt ∈ ⨆ i, Proj.basicOpen 𝒜 (g i) := hcov hhq
        rw [TopologicalSpace.Opens.mem_iSup] at hx_mem
        obtain ⟨i, hi_mem⟩ := hx_mem
        obtain ⟨e, hge⟩ := he i
        have hge_p : (g i) ^ e ∈ p := hJp hge
        have hgi_p : g i ∈ p := hp_prime.mem_of_pow_mem e hge_p
        have hgi_core : g i ∈ (p.homogeneousCore 𝒜).toIdeal :=
          Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨m i, hg i⟩ hgi_p
        exact hi_mem hgi_core
      obtain ⟨N, hN⟩ := hh_rad
      have hN' : h ^ N • w = 0 := hN
      rw [← LocalizedModule.zero_mk (S := Submonoid.powers h) (1 : Submonoid.powers h),
        LocalizedModule.mk_eq]
      refine ⟨⟨h ^ N, N, rfl⟩, ?_⟩
      simpa [Submonoid.smul_def] using hN'
    have hoff_zero : ∀ d₀ ∈ S, d₀ ≠ k • (n : ℤ) →
        LocalizedModule.mk (DirectSum.decompose 𝓜 x d₀ : M)
          (⟨h ^ k, k, rfl⟩ : Submonoid.powers h) = 0 := by
      intro d₀ hd₀S hd₀ne
      apply hjoint_inj
      intro i
      have hunit : IsUnit (algebraMap R (Localization.Away (g i)) h) :=
        proj_open_inclusion_denominator_unit h (g i) n (m i) hh (hg i) hn (hm i) (hsub i)
      have hex : ∃ (q : ℕ) (b : R), b ∈ 𝒜ℤ (q • (m i : ℤ) - (n : ℤ)) ∧
          algebraMap R (Localization (Submonoid.powers (g i))) h *
            IsLocalization.mk' (Localization (Submonoid.powers (g i))) b
              (⟨g i ^ q, q, rfl⟩ : Submonoid.powers (g i)) = 1 := by
        obtain ⟨u, hu⟩ := hunit.exists_right_inv
        obtain ⟨⟨c, ⟨_, q, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective
          (Submonoid.powers (g i)) u
        have h1 : algebraMap R (Localization (Submonoid.powers (g i))) (h * c) =
            algebraMap R (Localization (Submonoid.powers (g i))) (g i ^ q) := by
          have := congrArg (· * algebraMap R (Localization (Submonoid.powers (g i))) (g i ^ q)) hu
          simp only [one_mul, mul_assoc] at this
          rw [IsLocalization.mk'_spec] at this
          simpa [map_mul] using this
        obtain ⟨⟨_, t₀, rfl⟩, ht₀⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers (g i))
          (Localization (Submonoid.powers (g i)))).1 h1
        simp only at ht₀
        refine ⟨q, DirectSum.decompose 𝒜ℤ c (q • (m i : ℤ) - (n : ℤ)), SetLike.coe_mem _, ?_⟩
        have hmem : g i ^ t₀ * h ∈ 𝒜ℤ (t₀ • (m i : ℤ) + (n : ℤ)) :=
          SetLike.mul_mem_graded (SetLike.pow_mem_graded t₀ (hgℤ i)) hhℤ
        have h2 := DirectSum.coe_decompose_mul_add_of_left_mem 𝒜ℤ
          (b := c) (j := q • (m i : ℤ) - (n : ℤ)) hmem
        have h3 : t₀ • (m i : ℤ) + (n : ℤ) + (q • (m i : ℤ) - (n : ℤ)) =
            (t₀ + q) • (m i : ℤ) := by
          rw [add_smul]; abel
        rw [h3, show g i ^ t₀ * h * c = g i ^ (t₀ + q) by rw [pow_add, ← ht₀]; ring,
          DirectSum.decompose_of_mem_same 𝒜ℤ (SetLike.pow_mem_graded (t₀ + q) (hgℤ i))] at h2
        have h4 : algebraMap R (Localization (Submonoid.powers (g i)))
            (h * DirectSum.decompose 𝒜ℤ c (q • (m i : ℤ) - (n : ℤ))) =
            algebraMap R (Localization (Submonoid.powers (g i))) (g i ^ q) := by
          rw [IsLocalization.eq_iff_exists (Submonoid.powers (g i))]
          refine ⟨⟨_, t₀, rfl⟩, ?_⟩
          simp only
          rw [pow_add] at h2
          rw [h2]
          ring
        have hs : IsUnit (algebraMap R (Localization (Submonoid.powers (g i))) (g i ^ q)) :=
          IsLocalization.map_units (Localization (Submonoid.powers (g i)))
            (⟨g i ^ q, q, rfl⟩ : Submonoid.powers (g i))
        refine hs.mul_left_inj.1 ?_
        have h5 := IsLocalization.mk'_spec (Localization (Submonoid.powers (g i)))
          (DirectSum.decompose 𝒜ℤ c (q • (m i : ℤ) - (n : ℤ)) : R)
          (⟨g i ^ q, q, rfl⟩ : Submonoid.powers (g i))
        rw [mul_assoc, h5, ← map_mul, h4, one_mul]
      obtain ⟨q, b, hb, hgb⟩ := hex
      set u : Localization (Submonoid.powers (g i)) :=
        IsLocalization.mk' (Localization (Submonoid.powers (g i))) b
          (⟨g i ^ q, q, rfl⟩ : Submonoid.powers (g i))
      have hgu : ∀ l : ℕ, algebraMap R (Localization (Submonoid.powers (g i))) (h ^ l) * u ^ l
          = 1 := by
        intro l
        rw [map_pow, ← mul_pow, hgb, one_pow]
      have hi : ∀ s : Submonoid.powers h,
          IsUnit (algebraMap R (Module.End R (LocalizedModule.Away (g i) M)) s) := by
        rintro ⟨_, l, rfl⟩
        rw [Module.End.isUnit_iff]
        refine Function.bijective_iff_has_inverse.2
          ⟨fun z => u ^ l • z, fun z => ?_, fun z => ?_⟩
        · simp only [Module.algebraMap_end_apply]
          rw [← algebraMap_smul (Localization (Submonoid.powers (g i))) (h ^ l) z, ← mul_smul,
            mul_comm, hgu, one_smul]
        · simp only [Module.algebraMap_end_apply]
          rw [← algebraMap_smul (Localization (Submonoid.powers (g i))) (h ^ l) (u ^ l • z),
            ← mul_smul, hgu, one_smul]
      let ψ : LocalizedModule.Away h M →ₗ[R] LocalizedModule.Away (g i) M :=
        IsLocalizedModule.lift (Submonoid.powers h)
          (LocalizedModule.mkLinearMap (Submonoid.powers h) M)
          (LocalizedModule.mkLinearMap (Submonoid.powers (g i)) M) hi
      have hψ1 : ∀ y : M, ψ (LocalizedModule.mk y 1) = LocalizedModule.mk y 1 := by
        intro y
        have := LinearMap.congr_fun (IsLocalizedModule.lift_comp (Submonoid.powers h)
          (LocalizedModule.mkLinearMap (Submonoid.powers h) M)
          (LocalizedModule.mkLinearMap (Submonoid.powers (g i)) M) hi) y
        simpa using this
      have hub : u * algebraMap R (Localization (Submonoid.powers (g i))) (g i ^ q) =
          algebraMap R (Localization (Submonoid.powers (g i))) b :=
        IsLocalization.mk'_spec (Localization (Submonoid.powers (g i))) b
          (⟨g i ^ q, q, rfl⟩ : Submonoid.powers (g i))
      have hgb' : ∃ t₀ : Submonoid.powers (g i),
          (t₀ : R) * (h ^ k * b ^ k) = (t₀ : R) * g i ^ (q * k) := by
        have h1 : algebraMap R (Localization (Submonoid.powers (g i))) (h ^ k * b ^ k) =
            algebraMap R (Localization (Submonoid.powers (g i))) (g i ^ (q * k)) := by
          rw [map_mul, map_pow, map_pow, ← mul_pow, ← hub, ← mul_assoc, hgb, one_mul, map_pow,
            map_pow, ← pow_mul]
        exact (IsLocalization.eq_iff_exists (Submonoid.powers (g i))
          (Localization (Submonoid.powers (g i)))).1 h1
      have hψmk : ∀ y : M, ψ (LocalizedModule.mk y (⟨h ^ k, k, rfl⟩ : Submonoid.powers h)) =
          LocalizedModule.mk (b ^ k • y)
            (⟨g i ^ (q * k), q * k, rfl⟩ : Submonoid.powers (g i)) := by
        intro y
        refine (Module.End.isUnit_iff _ |>.1 (hi ⟨h ^ k, k, rfl⟩)).1 ?_
        simp only [Module.algebraMap_end_apply]
        have e1 : h ^ k • ψ (LocalizedModule.mk y ⟨h ^ k, k, rfl⟩) =
            LocalizedModule.mk y 1 := by
          rw [← map_smul, LocalizedModule.smul'_mk]
          have := LocalizedModule.mk_cancel (⟨h ^ k, k, rfl⟩ : Submonoid.powers h) y
          rw [Submonoid.smul_def] at this
          rw [this, hψ1]
        have e2 : h ^ k • LocalizedModule.mk (b ^ k • y)
            (⟨g i ^ (q * k), q * k, rfl⟩ : Submonoid.powers (g i)) = LocalizedModule.mk y 1 := by
          rw [LocalizedModule.smul'_mk, smul_smul, LocalizedModule.mk_eq]
          obtain ⟨t₀, ht₀⟩ := hgb'
          refine ⟨t₀, ?_⟩
          simp only [one_smul, Submonoid.smul_def, smul_smul]
          rw [ht₀]
        exact e1.trans e2.symm
      have hti := ht i hi
      obtain ⟨r, y, hy, hψx_eq⟩ := hmem_deg0 i _ hti
      change ψ (LocalizedModule.mk x ⟨h ^ k, k, rfl⟩) = _ at hψx_eq
      rw [hψmk x, LocalizedModule.mk_eq] at hψx_eq
      obtain ⟨⟨_, s, rfl⟩, heq⟩ := hψx_eq
      simp only [Submonoid.smul_def] at heq
      set targetDeg : ℤ := (s + r + q * k) • (m i : ℤ) + (d₀ - k • (n : ℤ))
      have hdecomp_eq := congrArg (fun z : M => (DirectSum.decompose 𝓜 z targetDeg : M)) heq
      have hrhs_mem : g i ^ s • g i ^ (q * k) • y ∈ 𝓜 ((s + q * k + r) • (m i : ℤ)) := by
        have h1 : g i ^ (q * k) • y ∈ 𝓜 ((q * k + r) • (m i : ℤ)) := by
          rw [add_smul]
          exact SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded (q * k) (hgℤ i)) hy
        have h2 : g i ^ s • (g i ^ (q * k) • y) ∈ 𝓜 (s • (m i : ℤ) + (q * k + r) • (m i : ℤ)) :=
          SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded s (hgℤ i)) h1
        have hdeg : s • (m i : ℤ) + (q * k + r) • (m i : ℤ) = (s + q * k + r) • (m i : ℤ) := by
          simp only [nsmul_eq_mul]; push_cast; ring
        rwa [hdeg] at h2
      have hrhs_ne : (s + q * k + r) • (m i : ℤ) ≠ targetDeg := by
        intro hcontra
        apply hd₀ne
        dsimp only [targetDeg] at hcontra
        simp only [nsmul_eq_mul] at hcontra ⊢
        push_cast at hcontra ⊢
        linarith
      have hrhs_zero : (DirectSum.decompose 𝓜 (g i ^ s • g i ^ (q * k) • y) targetDeg : M) = 0 :=
        DirectSum.decompose_of_mem_ne 𝓜 hrhs_mem hrhs_ne
      rw [hrhs_zero] at hdecomp_eq
      have hlhs_mem : ∀ d : ℤ,
          g i ^ s • g i ^ r • (b ^ k • (DirectSum.decompose 𝓜 x d : M)) ∈
            𝓜 ((s + r + q * k) • (m i : ℤ) + (d - k • (n : ℤ))) := by
        intro d
        have h1 : b ^ k • (DirectSum.decompose 𝓜 x d : M) ∈
            𝓜 (k • (q • (m i : ℤ) - (n : ℤ)) + d) :=
          SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded k hb)
            (SetLike.coe_mem (DirectSum.decompose 𝓜 x d))
        have h2 : g i ^ r • (b ^ k • (DirectSum.decompose 𝓜 x d : M)) ∈
            𝓜 (r • (m i : ℤ) + (k • (q • (m i : ℤ) - (n : ℤ)) + d)) :=
          SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded r (hgℤ i)) h1
        have h3 : g i ^ s • (g i ^ r • (b ^ k • (DirectSum.decompose 𝓜 x d : M))) ∈
            𝓜 (s • (m i : ℤ) + (r • (m i : ℤ) + (k • (q • (m i : ℤ) - (n : ℤ)) + d))) :=
          SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded s (hgℤ i)) h2
        have hdeg : s • (m i : ℤ) + (r • (m i : ℤ) + (k • (q • (m i : ℤ) - (n : ℤ)) + d)) =
            (s + r + q * k) • (m i : ℤ) + (d - k • (n : ℤ)) := by
          simp only [nsmul_eq_mul]; push_cast; ring
        rwa [hdeg] at h3
      have hlhs_expand : g i ^ s • g i ^ r • (b ^ k • x) =
          ∑ d ∈ S, g i ^ s • g i ^ r • (b ^ k • (DirectSum.decompose 𝓜 x d : M)) := by
        conv_lhs => rw [← hx_sum]
        simp only [Finset.smul_sum]
      rw [hlhs_expand, DirectSum.decompose_sum, DFinsupp.finsetSum_apply,
        Submodule.coe_sum] at hdecomp_eq
      have hsum_single :
          (∑ d ∈ S, (DirectSum.decompose 𝓜
            (g i ^ s • g i ^ r • (b ^ k • (DirectSum.decompose 𝓜 x d : M))) targetDeg : M)) =
          g i ^ s • g i ^ r • (b ^ k • (DirectSum.decompose 𝓜 x d₀ : M)) := by
        rw [Finset.sum_eq_single_of_mem d₀ hd₀S]
        · exact DirectSum.decompose_of_mem_same 𝓜 (hlhs_mem d₀)
        · intro d _ hne
          apply DirectSum.decompose_of_mem_ne 𝓜 (hlhs_mem d)
          intro hcontra
          apply hne
          dsimp only [targetDeg] at hcontra
          linarith
      rw [hsum_single] at hdecomp_eq
      have hψd₀_zero : ψ (LocalizedModule.mk (DirectSum.decompose 𝓜 x d₀ : M)
          (⟨h ^ k, k, rfl⟩ : Submonoid.powers h)) = 0 := by
        rw [hψmk, ← LocalizedModule.zero_mk (S := Submonoid.powers (g i)) (1 : Submonoid.powers (g i)),
          LocalizedModule.mk_eq]
        refine ⟨⟨g i ^ (s + r), s + r, rfl⟩, ?_⟩
        simp only [Submonoid.smul_def, one_smul, smul_zero, pow_add, mul_smul]
        exact hdecomp_eq
      have hmk1_zero : LocalizedModule.mk (DirectSum.decompose 𝓜 x d₀ : M)
          (1 : Submonoid.powers (g i)) = 0 := by
        calc LocalizedModule.mk (DirectSum.decompose 𝓜 x d₀ : M) (1 : Submonoid.powers (g i))
            = ψ (LocalizedModule.mk (DirectSum.decompose 𝓜 x d₀ : M)
                (1 : Submonoid.powers h)) := (hψ1 _).symm
          _ = ψ (h ^ k • LocalizedModule.mk (DirectSum.decompose 𝓜 x d₀ : M)
                (⟨h ^ k, k, rfl⟩ : Submonoid.powers h)) := by
              rw [LocalizedModule.smul'_mk]
              have := LocalizedModule.mk_cancel (⟨h ^ k, k, rfl⟩ : Submonoid.powers h)
                (DirectSum.decompose 𝓜 x d₀ : M)
              rw [Submonoid.smul_def] at this
              rw [this]
          _ = h ^ k • ψ (LocalizedModule.mk (DirectSum.decompose 𝓜 x d₀ : M)
                (⟨h ^ k, k, rfl⟩ : Submonoid.powers h)) := map_smul ψ _ _
          _ = 0 := by rw [hψd₀_zero, smul_zero]
      exact hmk1_zero
    have hmk_sum : ∀ (T : Finset ℤ) (f : ℤ → M),
        LocalizedModule.mk (∑ d ∈ T, f d) (⟨h ^ k, k, rfl⟩ : Submonoid.powers h) =
        ∑ d ∈ T, LocalizedModule.mk (f d) (⟨h ^ k, k, rfl⟩ : Submonoid.powers h) := by
      intro T f
      induction T using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact LocalizedModule.zero_mk _
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        rw [LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [Submonoid.smul_def, one_smul, smul_add, mul_smul]
    rw [← hx_sum, hmk_sum]
    by_cases hmemk : k • (n : ℤ) ∈ S
    · rw [Finset.sum_eq_single_of_mem (k • (n : ℤ)) hmemk (fun d hd hne => hoff_zero d hd hne)]
      rw [mem_associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization_iff]
      let : Module (HomogeneousLocalization.Away 𝒜ℤ h) (LocalizedModule.Away h M) :=
        @Module.compHom (Localization (Submonoid.powers h))
          (HomogeneousLocalization.Away 𝒜ℤ h) (LocalizedModule.Away h M)
          inferInstance inferInstance
          (LocalizedModule.moduleOfIsLocalization
            (S := Submonoid.powers h) (M := M) (T := Localization (Submonoid.powers h)))
          inferInstance
          (algebraMap (HomogeneousLocalization.Away 𝒜ℤ h)
            (Localization (Submonoid.powers h)))
      exact Submodule.subset_span
        ⟨k, (DirectSum.decompose 𝓜 x (k • (n : ℤ)) : M), SetLike.coe_mem _,
          SetLike.pow_mem_graded k hhℤ, rfl⟩
    · rw [Finset.sum_eq_zero (fun d hd => hoff_zero d hd (fun heq => hmemk (heq ▸ hd)))]
      exact Submodule.zero_mem _

end HodgeAtoms
