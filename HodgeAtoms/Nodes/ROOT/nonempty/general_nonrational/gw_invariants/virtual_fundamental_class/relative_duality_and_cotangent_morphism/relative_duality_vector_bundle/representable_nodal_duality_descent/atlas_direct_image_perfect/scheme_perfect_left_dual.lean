module

public import HodgeAtoms.Nodes.Concepts.ProperFlatFinitelyPresentedPerfectPushforwardChild2
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_duality_arbitrary_base_change_public.schemeDerivedMonoidal
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.schemeDerivedPerfectDualizable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard

/-- Any perfect object of the derived category of a scheme admits a left exact pairing with
another object for the canonical derived monoidal structure. -/
theorem schemeDerivedIsPerfect_exists_leftExactPairing (X : Scheme.{0})
    (Z : DerivedCategory X.Modules) (hZ : Nodes.Concepts.schemeDerivedIsPerfect Z) :
    ∃ D : DerivedCategory X.Modules,
      Nonempty (@CategoryTheory.ExactPairing (DerivedCategory X.Modules) _
        (schemeDerivedMonoidal X) D Z) := by
  obtain ⟨D, -, ⟨p⟩⟩ := HodgeAtoms.schemeDerivedIsPerfect_exists_exactPairing X Z hZ
  letI : MonoidalCategory (DerivedCategory X.Modules) := schemeDerivedMonoidal X
  letI : BraidedCategory (DerivedCategory X.Modules) :=
    (derived_symmetric_monoidal_tensor X.sheaf).toBraidedCategory
  letI : ExactPairing Z D := p
  exact ⟨D, ⟨CategoryTheory.BraidedCategory.exactPairing_swap Z D⟩⟩

end HodgeAtoms
