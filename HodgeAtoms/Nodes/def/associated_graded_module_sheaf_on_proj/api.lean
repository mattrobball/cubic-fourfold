module

public import HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj
import all HodgeAtoms.Nodes.«def».associated_graded_module_sheaf_on_proj

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.ProjectiveSpectrum (Proj.structureSheaf)

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- Sections of the associated graded module sheaf on Proj are exactly the pointwise
families into the localizations at homogeneous primes that are locally homogeneous
fractions of degree zero: near every point they are given by one numerator in a single
graded piece of the module and one denominator of the same degree in the ring. -/
theorem associatedGradedModuleSheafOnProj_section_exists_iff
    {M : Type} [AddCommGroup M] [Module R M]
    [Module ℂ M] [IsScalarTower ℂ R M]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    (X : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
    (f : ∀ y : X.unop, LocalizedModule
      (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) M) :
    (∃ s : (associatedGradedModuleSheafOnProj 𝓜).val.obj X, ∀ y : X.unop, s.1 y = f y) ↔
      ∀ y : X.unop, ∃ (V : Opens (ProjectiveSpectrum.top 𝒜)) (_ : y.1 ∈ V)
        (j : V ⟶ X.unop) (i : ℕ) (b : M) (t : R) (_ : b ∈ 𝓜 (i : ℤ)) (_ : t ∈ 𝒜 i)
        (h : ∀ z : V, t ∉ z.1.asHomogeneousIdeal),
        ∀ z : V, f (j z) = LocalizedModule.mk b ⟨t, h z⟩ := by
  constructor
  · rintro ⟨s, hs⟩ y
    obtain ⟨V, hxV, j, i, b, t, hb, ht, h, heq⟩ := s.2 y
    exact ⟨V, hxV, j, i, b, t, hb, ht, h, fun z => by rw [← hs (j z)]; exact heq z⟩
  · intro h
    exact ⟨⟨f, h⟩, fun _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation laws for sections of the associated graded module sheaf on Proj:
restriction to a smaller open evaluates at the corresponding point, and the module
action of a structure-sheaf section evaluates as the pointwise scalar action in the
localization at that point. -/
theorem associatedGradedModuleSheafOnProj_eval_apply
    {M : Type} [AddCommGroup M] [Module R M]
    [Module ℂ M] [IsScalarTower ℂ R M]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜] :
    (∀ {X Y : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ} (k : X ⟶ Y)
      (s : (associatedGradedModuleSheafOnProj 𝓜).val.obj X) (y : Y.unop),
      (((associatedGradedModuleSheafOnProj 𝓜).val.map k s).1 y) = s.1 (k.unop y)) ∧
    (∀ (X : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
      (r : (Proj 𝒜).ringCatSheaf.obj.obj X)
      (s : (associatedGradedModuleSheafOnProj 𝓜).val.obj X) (y : X.unop),
      (r • s).1 y =
        (((show (Proj.structureSheaf 𝒜).1.obj X from r).1 y).val) • s.1 y) := by
  constructor
  · intro X Y k s y
    with_unfolding_all rfl
  · intro X r s y
    let S := @Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime
    let c : Localization S :=
      ((show (Proj.structureSheaf 𝒜).1.obj X from r).1 y).val
    have smul_agree (m : LocalizedModule S M) :
        @SMul.smul (Localization S) (LocalizedModule S M)
          (LocalizedModule.smulOfIsLocalization (S := S) (T := Localization S) (M := M)) c m =
          c • m := by
      induction m using LocalizedModule.induction_on with
      | h b t =>
        let sec := IsLocalization.sec S c
        have hL : @SMul.smul (Localization S) (LocalizedModule S M)
            (LocalizedModule.smulOfIsLocalization (S := S) (T := Localization S) (M := M))
            c (LocalizedModule.mk b t) =
            LocalizedModule.mk (sec.1 • b) (sec.2 * t) := by
          with_unfolding_all rfl
        have hc : Localization.mk sec.1 sec.2 = c := by
          rw [Localization.mk_eq_mk']
          exact IsLocalization.mk'_sec (M := S) (Localization S) c
        rw [hL, ← hc, LocalizedModule.mk_smul_mk]
    have h1 : (r • s).1 y =
        @SMul.smul (Localization S) (LocalizedModule S M)
          (LocalizedModule.smulOfIsLocalization (S := S) (T := Localization S) (M := M))
          c (s.1 y) := by
      rw [Submodule.coe_smul]
      with_unfolding_all rfl
    rw [h1]
    exact smul_agree (s.1 y)

end HodgeAtoms
