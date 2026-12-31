module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphismChild2
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.LinearAlgebra.Graded.Shift

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry TopCat
open AlgebraicGeometry.ProjectiveSpectrum (Proj.structureSheaf)

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- The pointwise localization map sends locally represented homogeneous sections
to locally represented homogeneous sections. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphism.child3"]
def gradedModuleInducedSheafMorphismSectionMap
    {M N : Type}
    [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]
    (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝒜ℤ 𝓜]
    (𝓝 : ℤ → Submodule ℂ N) [DirectSum.Decomposition 𝓝]
    [SetLike.GradedSMul 𝒜ℤ 𝓝]
    (ψ : M →ₗ[R] N)
    (hψ : LinearMap.IsHomogeneous ψ 𝓜 𝓝 0) :
    ∀ U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ,
      { f : (associatedGradedModuleSheafOnProj 𝓜).val.obj U →
          (associatedGradedModuleSheafOnProj 𝓝).val.obj U //
        (∀ s x, (f s).1 x = LocalizedModule.map
          (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) ψ (s.1 x)) ∧
        ∀ (r : (Proj 𝒜).ringCatSheaf.obj.obj U)
          (s : (associatedGradedModuleSheafOnProj 𝓜).val.obj U),
          f (r • s) = r • f s } := by
  classical
  intro U
  let Tm : ProjectiveSpectrum.top 𝒜 → Type := fun x =>
    LocalizedModule (@Ideal.primeCompl R _ x.asHomogeneousIdeal.toIdeal x.isPrime) M
  let Tn : ProjectiveSpectrum.top 𝒜 → Type := fun x =>
    LocalizedModule (@Ideal.primeCompl R _ x.asHomogeneousIdeal.toIdeal x.isPrime) N
  let Pm : PrelocalPredicate Tm :=
    { pred := fun {U} f => ∃ (i : ℕ) (b : M) (t : R) (_ : b ∈ 𝓜 (i : ℤ))
          (_ : t ∈ 𝒜 i) (h : ∀ y : U, t ∉ y.1.asHomogeneousIdeal),
          ∀ y : U, f y = LocalizedModule.mk b ⟨t, h y⟩
      res := by
        intro U V k f hf
        rcases hf with ⟨i, b, t, hb, ht, h, heq⟩
        exact ⟨i, b, t, hb, ht, fun y => h (k y), fun y => heq (k y)⟩ }
  let Pn : PrelocalPredicate Tn :=
    { pred := fun {U} f => ∃ (i : ℕ) (b : N) (t : R) (_ : b ∈ 𝓝 (i : ℤ))
          (_ : t ∈ 𝒜 i) (h : ∀ y : U, t ∉ y.1.asHomogeneousIdeal),
          ∀ y : U, f y = LocalizedModule.mk b ⟨t, h y⟩
      res := by
        intro U V k f hf
        rcases hf with ⟨i, b, t, hb, ht, h, heq⟩
        exact ⟨i, b, t, hb, ht, fun y => h (k y), fun y => heq (k y)⟩ }
  let rawAt (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
      (s : ∀ x : U.unop, Tm x.1) : ∀ x : U.unop, Tn x.1 := fun x =>
    LocalizedModule.map
      (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime) ψ (s x)
  have raw_preserves (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
      (s : ∀ x : U.unop, Tm x.1) (hs : Pm.sheafify.pred s) :
      Pn.sheafify.pred (rawAt U s) := by
    intro x
    obtain ⟨V, hxV, iVU, hlocal⟩ := hs x
    obtain ⟨d, b, t, hb, ht, hnot, heq⟩ := hlocal
    refine ⟨V, hxV, iVU, d, ψ b, t, ?_, ht, hnot, ?_⟩
    · simpa using (hψ.map_mem (p := (d : ℤ)) hb)
    · intro y
      have e := heq y
      change s (iVU y) = _ at e
      change LocalizedModule.map
          (@Ideal.primeCompl R _ (iVU y).1.asHomogeneousIdeal.toIdeal (iVU y).1.isPrime) ψ
          (s (iVU y)) = _
      rw [e, LocalizedModule.map_mk]
  let f : (associatedGradedModuleSheafOnProj 𝓜).val.obj U →
      (associatedGradedModuleSheafOnProj 𝓝).val.obj U :=
    fun s => ⟨rawAt U s.1, raw_preserves U s.1 s.2⟩
  refine ⟨f, ?_⟩
  constructor
  · intro s x
    rfl
  · intro r s
    apply Subtype.ext
    funext x
    exact gradedModuleInducedSheafMorphismSectionSMul 𝓜 𝓝 ψ hψ U r s (f s)
      (by intro y; rfl) x

end HodgeAtoms
