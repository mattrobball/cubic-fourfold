module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.components_dominate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_finite_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.generic_injection
public import Mathlib.AlgebraicGeometry.Noetherian
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The scheme-theoretic inverse image of an integral closed substack under a flat
morphism of separated finite-type DM stacks over a locally Noetherian scheme has finitely
many reduced irreducible components. -/
@[blueprint "dm_stack_inverse_image_components_finite"]
theorem inverse_image_components_finite
    {B : Scheme.{u}} [IsLocallyNoetherian B] {X Y : StackOver B}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (V : IntegralClosedSubstack Y) :
    Finite {Z : IntegralClosedSubstack X // IsInverseImageComponent f V Z} := by
  have hDom : ∀ (Z : IntegralClosedSubstack X), IsInverseImageComponent f V Z →
      ∀ (W : ClosedSubstack Y.X), W ≤ V.W →
        V.W ≤ W ∨ ¬ IsContainedInInverseImage f.left W Z.W :=
    fun Z hZ W hW => flat_components_dominate hX hY f hf V Z hZ W hW
  obtain ⟨B₀, hB₀, S, q, _, hFT, hQC, _, φ, hInj, _⟩ :=
    inverse_image_generic_injection hX hY f V hDom
  letI : IsNoetherian B₀ := hB₀
  have hFin := scheme_finite_type_finite_components q hFT hQC
  haveI : Finite (irreducibleComponents S) := hFin
  exact Finite.of_injective φ hInj

end HodgeAtoms.Stack
