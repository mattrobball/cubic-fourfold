module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.degree_zero_module_localization
public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_restriction_public.standardHomogeneous_mem_integer

import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_gluing.proj_ungraded_localization_gluing
import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj.standard_open_gluing.proj_degree_zero_of_local

@[expose] public section

noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Gluing for the standard-open modules `(M_g)_0` on `Proj R`: if the standard opens
`D₊(gᵢ)` cover `D₊(h)`, sections `sᵢ ∈ (M_{gᵢ})_0` whose images under the localization
restriction maps agree on every overlap `D₊(gᵢ gⱼ)` come from a unique section of
`(M_h)_0`. The restriction maps are the canonical localization lifts `M_g → M_{g'}`
(see `associatedGradedModuleSheafOnProjStandardOpenRestriction`); the invertibility
facts making these lifts defined are quantified over, and hold by proof irrelevance
whenever the opens are nested. -/
@[blueprint "def.associated_graded_module_sheaf_on_proj.standard_open_gluing"]
theorem associatedGradedModuleSheafOnProjStandardOpenGluing
    {M : Type} [AddCommGroup M] [Module R M]
    [Module ℂ M] [IsScalarTower ℂ R M]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    (h : R) (n : ℕ) (hh : h ∈ 𝒜 n) (hn : 0 < n)
    {ι : Type} (g : ι → R) (m : ι → ℕ)
    (hg : ∀ i, g i ∈ 𝒜 (m i)) (hm : ∀ i, 0 < m i)
    (hsub : ∀ i, Proj.basicOpen 𝒜 (g i) ≤ Proj.basicOpen 𝒜 h)
    (hcov : Proj.basicOpen 𝒜 h ≤ ⨆ i, Proj.basicOpen 𝒜 (g i))
    (s : ∀ i, associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓜
      ⟨(m i : ℤ), by exact_mod_cast hm i⟩
      ⟨g i, standardHomogeneous_mem_integer (m i) (g i) (hg i)⟩)
    (hcompat : ∀ i j
      (hi : ∀ u : Submonoid.powers (g i), IsUnit (algebraMap R
        (Module.End R (LocalizedModule.Away (g i * g j) M)) u))
      (hj : ∀ u : Submonoid.powers (g j), IsUnit (algebraMap R
        (Module.End R (LocalizedModule.Away (g i * g j) M)) u)),
      IsLocalizedModule.lift (Submonoid.powers (g i))
          (LocalizedModule.mkLinearMap (Submonoid.powers (g i)) M)
          (LocalizedModule.mkLinearMap (Submonoid.powers (g i * g j)) M) hi
          (s i : LocalizedModule.Away (g i) M) =
        IsLocalizedModule.lift (Submonoid.powers (g j))
          (LocalizedModule.mkLinearMap (Submonoid.powers (g j)) M)
          (LocalizedModule.mkLinearMap (Submonoid.powers (g i * g j)) M) hj
          (s j : LocalizedModule.Away (g j) M)) :
    ∃! t : associatedGradedModuleSheafOnProjDegreeZeroModuleLocalization 𝒜ℤ 𝓜
        ⟨(n : ℤ), by exact_mod_cast hn⟩
        ⟨h, standardHomogeneous_mem_integer n h hh⟩,
      ∀ i (hi : ∀ u : Submonoid.powers h, IsUnit (algebraMap R
          (Module.End R (LocalizedModule.Away (g i) M)) u)),
        IsLocalizedModule.lift (Submonoid.powers h)
            (LocalizedModule.mkLinearMap (Submonoid.powers h) M)
            (LocalizedModule.mkLinearMap (Submonoid.powers (g i)) M) hi
            (t : LocalizedModule.Away h M) =
          (s i : LocalizedModule.Away (g i) M) := by
  obtain ⟨t, ht, hu⟩ := projUngradedLocalizationGluing 𝒜 h n hh hn g m hg hm
    hsub hcov (fun i => (s i : LocalizedModule.Away (g i) M)) hcompat
  have hzero := projDegreeZeroOfLocal 𝓜 h n hh hn g m hg hm hsub hcov t (by
    intro i hi
    rw [ht i hi]
    exact (s i).property)
  refine ⟨⟨t, hzero⟩, ht, ?_⟩
  intro u hu'
  exact Subtype.ext (hu u.val hu')

end HodgeAtoms
