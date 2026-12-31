module

public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Unfolding characterization of `SubstackFunctionFieldPullback`. -/
theorem substackFunctionFieldPullback_def {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (S T : StackOver B)
    (W : IntegralClosedSubstack S) (Z : IntegralClosedSubstack T)
    (g : StackOver.Hom (Z.W.toStackOver T) (W.W.toStackOver S))
    (ψ : substackFunctionField S W →+* substackFunctionField T Z) :
    SubstackFunctionFieldPullback S T W Z g ψ ↔
      let a := selectedCoarseDenseAffineOpen S W
      let b := selectedCoarseDenseAffineOpen T Z
      letI : AlgebraicGeometry.IsIntegral a.2.2.1 := (selectedCoarseDenseAffineOpen_properties S W).2.2
      letI : AlgebraicGeometry.IsIntegral b.2.2.1 := (selectedCoarseDenseAffineOpen_properties T Z).2.2
      ∃ (c : b.1 ⟶ a.1) (U : Scheme.{u}) (i : U ⟶ b.2.2.1) (j : U ⟶ a.2.2.1),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (b.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
          (g.left.vcomp a.2.1.left)) ∧
        yoneda.map i ≫ b.2.2.2.1 ≫ c.left.hom = yoneda.map j ≫ a.2.2.2.1 ∧
        IsOpenImmersion i ∧ DenseRange i ∧ AlgebraicGeometry.IsIntegral U ∧ IsDominant i ∧ IsDominant j ∧
        (∀ [AlgebraicGeometry.IsIntegral U] [IsDominant i] [IsDominant j] (x : substackFunctionField S W),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (ψ x) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x) := by
  rfl

end HodgeAtoms.Stack.IntegralSubstack
