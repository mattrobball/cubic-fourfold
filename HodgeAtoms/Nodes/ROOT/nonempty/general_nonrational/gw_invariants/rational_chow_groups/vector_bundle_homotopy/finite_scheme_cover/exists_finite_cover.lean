module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import Mathlib.Basic.Complex.Basic

import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.vanishes_on_normalization_principal_divisor.integral_dm_stack_finite_scheme_cover

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

local notation "B" => Spec (CommRingCat.of ℂ)
local notation "schemeOverAsStack" Z =>
  StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

/-- A separated finite-type Deligne–Mumford stack over `Spec ℂ` admits a finite
surjective cover by a scheme separated and of finite type over `Spec ℂ`.
This is the case of Edidin–Hassett–Kresch–Vistoli, Theorem 2.7, where the
relative diagonal is proper and unramified, hence quasi-finite. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.exists_finite_cover"]
theorem finiteSchemeCoverExists (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    ∃ (Z : Over B) (p : StackOver.Hom (schemeOverAsStack Z) X),
      IsFiniteSurjectiveSchemeCoverDMStack X Z p :=
  integralDMStack_exists_finiteSchemeCover X hX.1 hX.2.1 hX.2.2

end HodgeAtoms.Stack
