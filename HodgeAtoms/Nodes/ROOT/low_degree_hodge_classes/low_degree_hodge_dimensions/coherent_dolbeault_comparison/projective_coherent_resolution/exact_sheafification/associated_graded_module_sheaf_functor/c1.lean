module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphism

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.GradedModuleCat.Basic

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Identity maps are sent to identities, and the induced sheaf morphism is the pointwise
localization of the underlying degree-zero graded linear map on every open section. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor.c1"]
theorem associatedGradedModuleSheafFunctor_map_id_and_pointwise :
    (∀ (M : TauCeti.GradedModuleCat.{0} 𝒜ℤ),
      gradedModuleInducedSheafMorphism M.grading.piece M.grading.piece
          ((𝟙 M : M ⟶ M).hom) ((𝟙 M : M ⟶ M).isHomogeneous) =
        𝟙 (associatedGradedModuleSheafOnProj M.grading.piece)) ∧
    (∀ {M N : Type}
      [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
      [AddCommGroup N] [Module R N] [Module ℂ N] [IsScalarTower ℂ R N]
      (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
      [SetLike.GradedSMul 𝒜ℤ 𝓜]
      (𝓝 : ℤ → Submodule ℂ N) [DirectSum.Decomposition 𝓝]
      [SetLike.GradedSMul 𝒜ℤ 𝓝]
      (ψ : M →ₗ[R] N)
      (hψ : LinearMap.IsHomogeneous ψ 𝓜 𝓝 0)
      (U : (Opens (Proj 𝒜))ᵒᵖ)
      (s : (associatedGradedModuleSheafOnProj 𝓜).val.obj U)
      (x : U.unop),
      ((gradedModuleInducedSheafMorphism 𝓜 𝓝 ψ hψ).val.app U s).1 x =
        LocalizedModule.map
          (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
          ψ (s.1 x)) := by
  have hpt : ∀ {M N : Type} [AddCommGroup M] [Module R M] [Module ℂ M]
      [IsScalarTower ℂ R M] [AddCommGroup N] [Module R N] [Module ℂ N]
      [IsScalarTower ℂ R N] (𝓜 : ℤ → Submodule ℂ M) [DirectSum.Decomposition 𝓜]
      [SetLike.GradedSMul 𝒜ℤ 𝓜] (𝓝 : ℤ → Submodule ℂ N)
      [DirectSum.Decomposition 𝓝] [SetLike.GradedSMul 𝒜ℤ 𝓝] (ψ : M →ₗ[R] N)
      (hψ : LinearMap.IsHomogeneous ψ 𝓜 𝓝 0)
      (U : (Opens (ProjectiveSpectrum.top 𝒜))ᵒᵖ)
      (s : (associatedGradedModuleSheafOnProj 𝓜).val.obj U) (y : U.unop),
      ((gradedModuleInducedSheafMorphism 𝓜 𝓝 ψ hψ).val.app U s).1 y =
        LocalizedModule.map
          (@Ideal.primeCompl R _ y.1.asHomogeneousIdeal.toIdeal y.1.isPrime) ψ (s.1 y) := by
    intro M N _ _ _ _ _ _ _ _ 𝓜 _ _ 𝓝 _ _ ψ hψ U s y
    exact (gradedModuleInducedSheafMorphismSectionMap 𝓜 𝓝 ψ hψ U).2.1 s y
  refine ⟨fun M => ?_,
    fun {M N} _ _ _ _ _ _ _ _ 𝓜 _ _ 𝓝 _ _ ψ hψ U s x => hpt 𝓜 𝓝 ψ hψ U s x⟩
  refine SheafOfModules.hom_ext ?_
  refine PresheafOfModules.hom_ext fun W => ?_
  refine ModuleCat.hom_ext ?_
  refine LinearMap.ext fun s => ?_
  apply Subtype.ext
  funext y
  rw [hpt M.grading.piece M.grading.piece ((𝟙 M : M ⟶ M).hom) ((𝟙 M : M ⟶ M).isHomogeneous)
      W s y,
    TauCeti.GradedModuleCat.hom_id, LocalizedModule.map_id]
  rfl

end HodgeAtoms
