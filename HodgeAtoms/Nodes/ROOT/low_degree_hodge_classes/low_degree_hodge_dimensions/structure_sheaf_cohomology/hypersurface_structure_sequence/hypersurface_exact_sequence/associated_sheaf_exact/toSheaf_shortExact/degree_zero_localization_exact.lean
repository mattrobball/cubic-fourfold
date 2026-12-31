module

public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.degree_zero_module_localization
public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_restriction_public.standardHomogeneous_mem_integer
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.degree_zero_module_localization.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.toSheaf_shortExact.basic_open_section_localization
public import TauCeti.LinearAlgebra.Graded.LinearMap

public meta import HodgeAtoms.Blueprint.Attr

public section

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Degree-zero localization at a positive-degree homogeneous element preserves exactness of a
short exact sequence of graded modules: every element of a degree-zero localization is a single
homogeneous fraction, the localized maps preserve the degree-zero parts, the localized sequence
is exact in the middle, and the second localized map is surjective on degree-zero parts. -/
@[blueprint "degree_zero_localization_exact"]
theorem degreeZeroLocalizationExact
    {M N P : Type}
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]
    [AddCommGroup P] [Module R P] [Module ℂ P] [IsScalarTower ℂ R P]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    (𝓝 : ℤ → Submodule ℂ N) [DirectSum.Decomposition 𝓝]
    [SetLike.GradedSMul 𝒜ℤ 𝓝]
    (𝒬 : ℤ → Submodule ℂ P) [DirectSum.Decomposition 𝒬]
    [SetLike.GradedSMul 𝒜ℤ 𝒬]
    (f : M →ₗ[R] N) (hf : LinearMap.IsHomogeneous f 𝓜 𝓝 0)
    (g : N →ₗ[R] P) (hg : LinearMap.IsHomogeneous g 𝓝 𝒬 0)
    (hexact : Function.Exact f g) (hsurj : Function.Surjective g)
    (h : R) (e : ℕ) (hh : h ∈ 𝒜 e) (he : 0 < e) :
    (∀ {X : Type} [AddCommGroup X] [Module R X] [Module ℂ X] [IsScalarTower ℂ R X]
      (𝓧 : ℤ → Submodule ℂ X) [DirectSum.Decomposition 𝓧] [SetLike.GradedSMul 𝒜ℤ 𝓧]
      {z : LocalizedModule.Away h X},
      z ∈ associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓧
          ⟨(e : ℤ), by exact_mod_cast he⟩ ⟨h, standardHomogeneous_mem_integer e h hh⟩ →
        ∃ (k : ℕ) (m : X), m ∈ 𝓧 (k • (e : ℤ)) ∧
          z = LocalizedModule.mk m ⟨h ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩) ∧
    (∀ (x : LocalizedModule.Away h M),
      x ∈ associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓜
          ⟨(e : ℤ), by exact_mod_cast he⟩ ⟨h, standardHomogeneous_mem_integer e h hh⟩ →
      LocalizedModule.map (Submonoid.powers h) f x ∈
        associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓝
          ⟨(e : ℤ), by exact_mod_cast he⟩ ⟨h, standardHomogeneous_mem_integer e h hh⟩) ∧
    (∀ (y : LocalizedModule.Away h N),
      y ∈ associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓝
          ⟨(e : ℤ), by exact_mod_cast he⟩ ⟨h, standardHomogeneous_mem_integer e h hh⟩ →
      LocalizedModule.map (Submonoid.powers h) g y =
        0 → ∃ (x : LocalizedModule.Away h M),
          x ∈ associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓜
            ⟨(e : ℤ), by exact_mod_cast he⟩ ⟨h, standardHomogeneous_mem_integer e h hh⟩ ∧
          LocalizedModule.map (Submonoid.powers h) f x = y) ∧
    (∀ (z : LocalizedModule.Away h P),
      z ∈ associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝒬
          ⟨(e : ℤ), by exact_mod_cast he⟩ ⟨h, standardHomogeneous_mem_integer e h hh⟩ →
      ∃ (y : LocalizedModule.Away h N),
        y ∈ associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓝
          ⟨(e : ℤ), by exact_mod_cast he⟩ ⟨h, standardHomogeneous_mem_integer e h hh⟩ ∧
        LocalizedModule.map (Submonoid.powers h) g y = z) := by
  classical
  have hhZ : h ∈ 𝒜ℤ (e : ℤ) := standardHomogeneous_mem_integer e h hh
  have hsingle : ∀ {X : Type} [AddCommGroup X] [Module R X] [Module ℂ X]
      [IsScalarTower ℂ R X] (𝓧 : ℤ → Submodule ℂ X) [DirectSum.Decomposition 𝓧]
      [SetLike.GradedSMul 𝒜ℤ 𝓧] {z : LocalizedModule.Away h X},
      z ∈ associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓧
          ⟨(e : ℤ), by exact_mod_cast he⟩ ⟨h, hhZ⟩ →
        ∃ (k : ℕ) (m : X), m ∈ 𝓧 (k • (e : ℤ)) ∧
          z = LocalizedModule.mk m ⟨h ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩ := by
    intro X _ _ _ _ 𝓧 _ _ z hz
    exact (basicOpenSectionLocalization 𝓧 h e hh he).2.2.2 hz
  have hgen : ∀ {X : Type} [AddCommGroup X] [Module R X] [Module ℂ X]
      [IsScalarTower ℂ R X] (𝓧 : ℤ → Submodule ℂ X) [DirectSum.Decomposition 𝓧]
      [SetLike.GradedSMul 𝒜ℤ 𝓧] (k : ℕ) (m : X), m ∈ 𝓧 (k • (e : ℤ)) →
      LocalizedModule.mk m ⟨h ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩ ∈
        associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓧
          ⟨(e : ℤ), by exact_mod_cast he⟩ ⟨h, hhZ⟩ := by
    intro X _ _ _ _ 𝓧 _ _ k m hm
    rw [mem_associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization_iff]
    let : Module (HomogeneousLocalization.Away 𝒜ℤ h) (LocalizedModule.Away h X) :=
      @Module.compHom (Localization (Submonoid.powers h))
        (HomogeneousLocalization.Away 𝒜ℤ h) (LocalizedModule.Away h X)
        inferInstance inferInstance
        (LocalizedModule.moduleOfIsLocalization
          (S := Submonoid.powers h) (M := X)
          (T := Localization (Submonoid.powers h)))
        inferInstance
        (algebraMap (HomogeneousLocalization.Away 𝒜ℤ h)
          (Localization (Submonoid.powers h)))
    exact Submodule.subset_span ⟨k, m, hm, SetLike.pow_mem_graded k hhZ, rfl⟩
  have hcomp : ∀ {X Y : Type} [AddCommGroup X] [Module R X] [Module ℂ X]
      [IsScalarTower ℂ R X] [AddCommGroup Y] [Module R Y] [Module ℂ Y]
      [IsScalarTower ℂ R Y] (𝓧 : ℤ → Submodule ℂ X) (𝓨 : ℤ → Submodule ℂ Y)
      [DirectSum.Decomposition 𝓧] [DirectSum.Decomposition 𝓨]
      [SetLike.GradedSMul 𝒜ℤ 𝓧] [SetLike.GradedSMul 𝒜ℤ 𝓨]
      (ψ : X →ₗ[R] Y) (hψ : LinearMap.IsHomogeneous ψ 𝓧 𝓨 0) (d : ℤ) (x : X),
      ψ (DirectSum.decompose 𝓧 x d : X) = (DirectSum.decompose 𝓨 (ψ x) d : Y) := by
    intro X Y _ _ _ _ _ _ _ _ 𝓧 𝓨 _ _ _ _ ψ hψ d x
    have hmem : ∀ s : ℤ, ψ (DirectSum.decompose 𝓧 x s : X) ∈ 𝓨 s := fun s => by
      simpa using hψ.map_mem (SetLike.coe_mem (DirectSum.decompose 𝓧 x s))
    have hxsum := DirectSum.sum_support_decompose 𝓧 x
    have hψx : ψ x = ∑ s ∈ (DirectSum.decompose 𝓧 x).support,
        ψ (DirectSum.decompose 𝓧 x s : X) := by
      conv_lhs => rw [← hxsum]
      rw [map_sum]
    rw [hψx, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
    by_cases hd : d ∈ (DirectSum.decompose 𝓧 x).support
    · rw [Finset.sum_eq_single_of_mem d hd
        (fun s _ hsd => DirectSum.decompose_of_mem_ne 𝓨 (hmem s) hsd)]
      rw [DirectSum.decompose_of_mem_same 𝓨 (hmem d)]
    · have hzero : (DirectSum.decompose 𝓧 x d : X) = 0 := by
        have h0 : DirectSum.decompose 𝓧 x d = 0 := by
          by_contra hne
          exact hd (DFinsupp.mem_support_iff.mpr hne)
        rw [h0]
        rfl
      rw [hzero, map_zero]
      have hsum0 : ∀ s ∈ (DirectSum.decompose 𝓧 x).support,
          ((DirectSum.decompose 𝓨 (ψ (DirectSum.decompose 𝓧 x s : X)) d) : Y) = 0 := by
        intro s hs
        apply DirectSum.decompose_of_mem_ne 𝓨 (hmem s)
        rintro rfl
        exact hd hs
      rw [Finset.sum_eq_zero hsum0]
  refine ⟨hsingle, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, m, hm, rfl⟩ := hsingle 𝓜 hx
    rw [LocalizedModule.map_mk]
    exact hgen 𝓝 k (f m) (by simpa using hf.map_mem hm)
  · intro y hy hgy
    obtain ⟨k, n, hn, rfl⟩ := hsingle 𝓝 hy
    rw [LocalizedModule.map_mk] at hgy
    have hmk0 : ∃ l : ℕ, (h ^ l) • (g n) = 0 := by
      have h0 := hgy
      rw [← LocalizedModule.zero_mk (S := Submonoid.powers h) (1 : Submonoid.powers h),
        LocalizedModule.mk_eq] at h0
      obtain ⟨⟨_, l, rfl⟩, hl⟩ := h0
      exact ⟨l, by simpa [Submonoid.smul_def] using hl⟩
    obtain ⟨l, hl⟩ := hmk0
    have hn'mem : (h ^ l) • n ∈ 𝓝 ((l + k) • (e : ℤ)) := by
      rw [add_smul]
      exact SetLike.GradedSMul.smul_mem (SetLike.pow_mem_graded l hhZ) hn
    have hgn' : g ((h ^ l) • n) = 0 := by
      rw [map_smul]
      exact hl
    obtain ⟨m0, hm0⟩ := (hexact _).mp hgn'
    have hfm : f (DirectSum.decompose 𝓜 m0 ((l + k) • (e : ℤ)) : M) = (h ^ l) • n := by
      have hc := hcomp 𝓜 𝓝 f hf ((l + k) • (e : ℤ)) m0
      rw [hm0, DirectSum.decompose_of_mem_same 𝓝 hn'mem] at hc
      exact hc
    refine ⟨LocalizedModule.mk (DirectSum.decompose 𝓜 m0 ((l + k) • (e : ℤ)) : M)
      ⟨h ^ (l + k), (Submonoid.mem_powers_iff _ _).2 ⟨l + k, rfl⟩⟩,
      hgen 𝓜 (l + k) _ (SetLike.coe_mem _), ?_⟩
    rw [LocalizedModule.map_mk, hfm, LocalizedModule.mk_eq]
    refine ⟨⟨_, l, rfl⟩, ?_⟩
    simp only [Submonoid.smul_def, smul_smul]
    rw [pow_add]
    congr 1
    ring
  · intro z hz
    obtain ⟨k, p, hp, rfl⟩ := hsingle 𝒬 hz
    obtain ⟨n0, hn0⟩ := hsurj p
    have hgn : g (DirectSum.decompose 𝓝 n0 (k • (e : ℤ)) : N) = p := by
      have hc := hcomp 𝓝 𝒬 g hg (k • (e : ℤ)) n0
      rw [hn0, DirectSum.decompose_of_mem_same 𝒬 hp] at hc
      exact hc
    refine ⟨LocalizedModule.mk (DirectSum.decompose 𝓝 n0 (k • (e : ℤ)) : N)
      ⟨h ^ k, (Submonoid.mem_powers_iff _ _).2 ⟨k, rfl⟩⟩,
      hgen 𝓝 k _ (SetLike.coe_mem _), ?_⟩
    rw [LocalizedModule.map_mk, hgn]

end HodgeAtoms
