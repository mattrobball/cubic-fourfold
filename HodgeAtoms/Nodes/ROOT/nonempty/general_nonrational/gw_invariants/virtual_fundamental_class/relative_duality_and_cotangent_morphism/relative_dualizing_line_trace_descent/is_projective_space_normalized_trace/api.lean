module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_space_normalized_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derived_section_evaluates_at_class.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Scheme.Modules (derivedAdjunction derivedPullbackStructureSheafIso
  derivedStructureSheaf)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

/-- Two normalized projective-space traces have a common section: one map `ξ : O_S ⟶ Rp_*W`
with `ξ ≫ τ₁ = 𝟙` and `ξ ≫ τ₂ = 𝟙`, and both traces are isomorphisms. -/
theorem IsProjectiveSpaceNormalizedTrace.exists_common_section
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) :
    let S := Spec (CommRingCat.of R)
    let A := homogeneousSubmodule R M
    let P := Proj A
    let p := projToSpec R M
    let T := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let W := (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T
    ∀ τ₁ τ₂ : R[p].obj W ⟶ derivedStructureSheaf S,
      IsProjectiveSpaceNormalizedTrace n b τ₁ →
      IsProjectiveSpaceNormalizedTrace n b τ₂ →
      ∃ ξ : derivedStructureSheaf S ⟶ R[p].obj W,
        ξ ≫ τ₁ = 𝟙 _ ∧ ξ ≫ τ₂ = 𝟙 _ ∧ IsIso τ₁ ∧ IsIso τ₂ := by
  intro S A P p T W τ₁ τ₂ h₁ h₂
  obtain ⟨hi₁, -, ξ₁, hξ₁, hs₁⟩ := h₁
  obtain ⟨hi₂, -, ξ₂, hξ₂, hs₂⟩ := h₂
  have he : ξ₁ = ξ₂ := derivedSectionEvaluatesAtClass.unique hξ₁ hξ₂
  exact ⟨ξ₁, hs₁, (congrArg (fun z => z ≫ τ₂) he).trans hs₂, hi₁, hi₂⟩

/-- A map satisfying the three clauses of `IsProjectiveSpaceNormalizedTrace`
(isomorphism, bijectivity on quasi-coherent complexes, and a section
evaluating to the top Čech class inverting it) is a normalized trace. -/
theorem IsProjectiveSpaceNormalizedTrace.of_triple
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) :
    let S := Spec (CommRingCat.of R)
    let A := homogeneousSubmodule R M
    let P := Proj A
    let p := projToSpec R M
    let T := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let W := (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T
    ∀ τ : R[p].obj W ⟶ derivedStructureSheaf S, IsIso τ →
      (∀ K : DerivedCategory P.Modules,
        (∀ j : ℤ, ((DerivedCategory.homologyFunctor P.Modules j).obj K).IsQuasicoherent) →
        Function.Bijective (fun a : K ⟶ W => R[p].map a ≫ τ)) →
      (∃ ξ : derivedStructureSheaf S ⟶ R[p].obj W,
        derivedSectionEvaluatesAtClass p T n (projectiveSpaceTopCechClass n b) ξ ∧
          ξ ≫ τ = 𝟙 (derivedStructureSheaf S)) →
      IsProjectiveSpaceNormalizedTrace n b τ := by
  intro S A P p T W τ h1 h2 h3
  exact ⟨h1, h2, h3⟩

end HodgeAtoms
