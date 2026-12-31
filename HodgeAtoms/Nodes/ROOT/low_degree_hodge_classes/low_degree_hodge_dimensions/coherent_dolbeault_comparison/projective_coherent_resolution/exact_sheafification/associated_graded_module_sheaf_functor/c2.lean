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

/-- The associated-sheaf morphism assigned to a composite graded-module map is the composite of
the assigned morphisms in the same order. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor.c2"]
theorem associatedGradedModuleSheafFunctor_map_comp
    {M N P : TauCeti.GradedModuleCat.{0} 𝒜ℤ} (f : M ⟶ N) (g : N ⟶ P) :
    gradedModuleInducedSheafMorphism M.grading.piece P.grading.piece
        (f ≫ g).hom (f ≫ g).isHomogeneous =
      gradedModuleInducedSheafMorphism M.grading.piece N.grading.piece
          f.hom f.isHomogeneous ≫
        gradedModuleInducedSheafMorphism N.grading.piece P.grading.piece
          g.hom g.isHomogeneous := by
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
  have hcomp : ∀ (S : Submonoid R) (ψ : N →ₗ[R] P) (φ : M →ₗ[R] N)
      (x : LocalizedModule S M),
      LocalizedModule.map S (ψ ∘ₗ φ) x =
        (LocalizedModule.map S ψ) ((LocalizedModule.map S φ) x) := by
    intro S ψ φ x
    induction x using LocalizedModule.induction_on with
    | h b t => simp [LocalizedModule.map_mk]
  refine SheafOfModules.hom_ext ?_
  refine PresheafOfModules.hom_ext fun W => ?_
  refine ModuleCat.hom_ext ?_
  refine LinearMap.ext fun s => ?_
  apply Subtype.ext
  funext y
  have h1 : (((gradedModuleInducedSheafMorphism M.grading.piece N.grading.piece
        f.hom f.isHomogeneous ≫
      gradedModuleInducedSheafMorphism N.grading.piece P.grading.piece
        g.hom g.isHomogeneous).val.app W s)).1 y =
      ((gradedModuleInducedSheafMorphism N.grading.piece P.grading.piece
          g.hom g.isHomogeneous).val.app W
        ((gradedModuleInducedSheafMorphism M.grading.piece N.grading.piece
          f.hom f.isHomogeneous).val.app W s)).1 y := rfl
  rw [hpt M.grading.piece P.grading.piece (f ≫ g).hom (f ≫ g).isHomogeneous W s y,
    h1,
    hpt N.grading.piece P.grading.piece g.hom g.isHomogeneous W
      ((gradedModuleInducedSheafMorphism M.grading.piece N.grading.piece
        f.hom f.isHomogeneous).val.app W s) y,
    hpt M.grading.piece N.grading.piece f.hom f.isHomogeneous W s y]
  rw [TauCeti.GradedModuleCat.hom_comp]
  exact hcomp _ _ _ _

end HodgeAtoms
