module

public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Graded.Shift

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum (Proj.structureSheaf)

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

set_option linter.unusedVariables false in
set_option backward.isDefEq.respectTransparency false in
/-- The pointwise localization of a graded linear map is compatible with the structure-sheaf
module actions on associated-sheaf sections. This is the sectionwise scalar law needed to package
the explicit localized maps as morphisms of `𝒪_P`-modules. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphism.child2"]
theorem gradedModuleInducedSheafMorphismSectionSMul
    {M N : Type}
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    (𝓝 : ℤ → Submodule ℂ N) [DirectSum.Decomposition 𝓝]
    [SetLike.GradedSMul 𝒜ℤ 𝓝]
    (ψ : M →ₗ[R] N) (hψ : LinearMap.IsHomogeneous ψ 𝓜 𝓝 0)
    (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
    (r : (Proj 𝒜).ringCatSheaf.obj.obj U)
    (s : (associatedGradedModuleSheafOnProj 𝓜).val.obj U)
    (t : (associatedGradedModuleSheafOnProj 𝓝).val.obj U)
    (ht : ∀ x : U.unop, t.1 x =
      LocalizedModule.map
        (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) ψ (s.1 x)) :
    ∀ x : U.unop,
      LocalizedModule.map
        (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) ψ ((r • s).1 x) =
          (r • t).1 x := by
  intro x
  let S := @Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime
  let c : Localization S :=
    ((show (Proj.structureSheaf 𝒜).1.obj U from r).1 x).val
  -- The sheaf action is `smulOfIsLocalization`; `LocalizedModule.map` is linear for the
  -- Ore localization action. They agree on fractions.
  have smul_agree {P : Type} [AddCommGroup P] [Module R P] (m : LocalizedModule S P) :
      @SMul.smul (Localization S) (LocalizedModule S P)
        (LocalizedModule.smulOfIsLocalization (S := S) (T := Localization S) (M := P)) c m =
        c • m := by
    induction m using LocalizedModule.induction_on with
    | h b t =>
      let sec := IsLocalization.sec S c
      have hL : @SMul.smul (Localization S) (LocalizedModule S P)
          (LocalizedModule.smulOfIsLocalization (S := S) (T := Localization S) (M := P))
          c (LocalizedModule.mk b t) =
          LocalizedModule.mk (sec.1 • b) (sec.2 * t) := by
        with_unfolding_all rfl
      have hc : Localization.mk sec.1 sec.2 = c := by
        rw [Localization.mk_eq_mk']
        exact IsLocalization.mk'_sec (M := S) (Localization S) c
      rw [hL, ← hc, LocalizedModule.mk_smul_mk]
  have hs : (r • s).1 x = c • s.1 x := by
    have h1 : (r • s).1 x =
        @SMul.smul (Localization S) (LocalizedModule S M)
          (LocalizedModule.smulOfIsLocalization (S := S) (T := Localization S) (M := M))
          c (s.1 x) := by
      rw [Submodule.coe_smul]
      with_unfolding_all rfl
    rw [h1]
    exact smul_agree (s.1 x)
  have ht' : (r • t).1 x = c • t.1 x := by
    have h1 : (r • t).1 x =
        @SMul.smul (Localization S) (LocalizedModule S N)
          (LocalizedModule.smulOfIsLocalization (S := S) (T := Localization S) (M := N))
          c (t.1 x) := by
      rw [Submodule.coe_smul]
      with_unfolding_all rfl
    rw [h1]
    exact smul_agree (t.1 x)
  calc
    LocalizedModule.map S ψ ((r • s).1 x)
        = LocalizedModule.map S ψ (c • s.1 x) := by rw [hs]
    _ = c • LocalizedModule.map S ψ (s.1 x) :=
      (LocalizedModule.map S ψ).map_smul c (s.1 x)
    _ = c • t.1 x := by rw [← ht x]
    _ = (r • t).1 x := by rw [ht']

end HodgeAtoms
