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

/-- A normalized trace of projective space is an isomorphism, and it has a section that evaluates
to the ordered top Čech class. -/
theorem IsProjectiveSpaceNormalizedTrace.exists_section
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) :
    let S := Spec (CommRingCat.of R)
    let A := homogeneousSubmodule R M
    let P := Proj A
    let p := projToSpec R M
    let T := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let W := (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T
    ∀ τ : R[p].obj W ⟶ derivedStructureSheaf S, IsProjectiveSpaceNormalizedTrace n b τ →
      IsIso τ ∧ ∃ ξ : derivedStructureSheaf S ⟶ R[p].obj W,
        derivedSectionEvaluatesAtClass p T n (projectiveSpaceTopCechClass n b) ξ ∧
          ξ ≫ τ = 𝟙 (derivedStructureSheaf S) :=
  fun _ h => ⟨h.1, h.2.2⟩

end HodgeAtoms
