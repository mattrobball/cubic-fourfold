module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

public meta import HodgeAtoms.Blueprint.Attr

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite TopologicalSpace AlgebraicGeometry

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- The specific functor in `associatedGradedModuleSheafFunctor` is additive: its arrow assignment
preserves zero morphisms and addition of morphisms for every pair of graded S-modules. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor_additive"]
theorem associatedGradedModuleSheafFunctor_additive :
    associatedGradedModuleSheafFunctor.Additive ∧
    PreservesZeroMorphisms associatedGradedModuleSheafFunctor ∧
    (∀ (M N : TauCeti.GradedModuleCat.{0} 𝒜ℤ),
      associatedGradedModuleSheafFunctor.map (0 : M ⟶ N) = 0) ∧
    (∀ (M N : TauCeti.GradedModuleCat.{0} 𝒜ℤ) (f g : M ⟶ N),
      associatedGradedModuleSheafFunctor.map (f + g) =
        associatedGradedModuleSheafFunctor.map f + associatedGradedModuleSheafFunctor.map g) := by
  have hfun : ∀ {M N : TauCeti.GradedModuleCat.{0} 𝒜ℤ} (u : M ⟶ N)
      (U : (Opens (Proj 𝒜))ᵒᵖ) (s : (associatedGradedModuleSheafFunctor.obj M).val.obj U)
      (x : U.unop),
      ((associatedGradedModuleSheafFunctor.map u).val.app U s).1 x =
        LocalizedModule.map
          (@Ideal.primeCompl R _ x.1.asHomogeneousIdeal.toIdeal x.1.isPrime)
          u.hom (s.1 x) := by
    intro M N u U s x
    exact associatedGradedModuleSheafFunctor_map_id_and_pointwise.2
      M.grading.piece N.grading.piece u.hom u.isHomogeneous U s x
  have hadd : ∀ (M N : TauCeti.GradedModuleCat.{0} 𝒜ℤ) (f g : M ⟶ N),
      associatedGradedModuleSheafFunctor.map (f + g) =
        associatedGradedModuleSheafFunctor.map f + associatedGradedModuleSheafFunctor.map g := by
    intro M N f g
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W =>
      ModuleCat.hom_ext (LinearMap.ext fun s => ?_))
    apply Subtype.ext
    funext y
    have h1 : ((associatedGradedModuleSheafFunctor.map f +
          associatedGradedModuleSheafFunctor.map g).val.app W s).1 y =
        ((associatedGradedModuleSheafFunctor.map f).val.app W s).1 y +
          ((associatedGradedModuleSheafFunctor.map g).val.app W s).1 y := rfl
    rw [hfun (f + g) W s y, TauCeti.GradedModuleCat.hom_add, h1,
      hfun f W s y, hfun g W s y, _root_.map_add, LinearMap.add_apply]
  haveI h : associatedGradedModuleSheafFunctor.Additive :=
    { map_add := fun {X Y} {f g} => hadd X Y f g }
  exact ⟨h, inferInstance, fun M N => Functor.map_zero _ M N, fun M N f g => Functor.map_add _⟩

end HodgeAtoms
