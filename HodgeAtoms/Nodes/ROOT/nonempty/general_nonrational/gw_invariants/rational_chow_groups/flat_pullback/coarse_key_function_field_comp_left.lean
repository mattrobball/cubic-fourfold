module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datumChild1.api
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pulling a function-field identity back along a dominant map from a
field spectrum: if `α` and `β` identify two rational-function pullbacks
through an arbitrary ring map `ψ` on the common source scheme, then the
composites with a dominant map `η` from the spectrum of a function field
do the same. This is the composition law for function-field pullbacks
along dominant morphisms, used for `hψ'` in
`flat_pullback_normalized_divisor_local_orders_lift_psi_coarse_key`. -/
@[blueprint "coarse_key_function_field_comp_left"]
theorem coarseKey_functionFieldMap_comp_left (Ω : Scheme.{u}) [AlgebraicGeometry.IsIntegral Ω]
    {E1 E2 : Scheme.{u}} [IrreducibleSpace E1] [IrreducibleSpace E2]
    (η : Spec (CommRingCat.of Ω.functionField) ⟶ Ω) [IsDominant η]
    (α : Ω ⟶ E1) [IsDominant α] (β : Ω ⟶ E2) [IsDominant β]
    (ψ : E2.functionField →+* E1.functionField)
    (h : ∀ x : E2.functionField,
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap α) (ψ x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap β) x) :
    ∀ [AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of Ω.functionField))] [IsDominant (η ≫ α)]
      [IsDominant (η ≫ β)] (x : E2.functionField),
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap (η ≫ α)) (ψ x) =
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap (η ≫ β)) x := by
  intro _ _ _ x
  have hcompα : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (η ≫ α)) (ψ x) =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap η)
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap α) (ψ x)) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp η α)) (ψ x)
  have hcompβ : (AlgebraicGeometry.Scheme.Hom.functionFieldMap (η ≫ β)) x =
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap η)
        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap β) x) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap_comp η β)) x
  rw [hcompα, hcompβ, h x]

end HodgeAtoms.Stack
