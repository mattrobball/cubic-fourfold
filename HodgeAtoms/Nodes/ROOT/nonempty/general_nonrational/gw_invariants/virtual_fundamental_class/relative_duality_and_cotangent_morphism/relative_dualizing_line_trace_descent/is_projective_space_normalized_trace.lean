module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.projective_space_top_cech_class
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.derived_section_evaluates_at_class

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

/-- The projective-space trace sends the ordered top Čech class to the unit
over the coefficient ring. -/
@[blueprint "is_projective_space_normalized_trace"]
noncomputable def IsProjectiveSpaceNormalizedTrace
    {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (n : ℕ)
    (b : Module.Basis (ULift.{u} (Fin (n + 1))) R M) :
    let S := Spec (CommRingCat.of R)
    let A := homogeneousSubmodule R M
    let P := Proj A
    let p := projToSpec R M
    let T := Proj.twistingSheaf A (-(n + 1 : ℤ))
    let W := (DerivedCategory.singleFunctor P.Modules (-(n : ℤ))).obj T
    (R[p].obj W ⟶ derivedStructureSheaf S) → Prop := by
  intro S A P p T W τ
  exact IsIso τ ∧
      (∀ K : DerivedCategory P.Modules,
        (∀ j : ℤ, ((DerivedCategory.homologyFunctor P.Modules j).obj K).IsQuasicoherent) →
        Function.Bijective (fun a : K ⟶ W => R[p].map a ≫ τ)) ∧
      ∃ ξ : derivedStructureSheaf S ⟶ R[p].obj W,
        derivedSectionEvaluatesAtClass p T n (projectiveSpaceTopCechClass n b) ξ ∧
          ξ ≫ τ = 𝟙 (derivedStructureSheaf S)

end HodgeAtoms
