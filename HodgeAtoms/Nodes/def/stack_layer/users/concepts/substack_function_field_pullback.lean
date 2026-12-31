module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField

/-!
# Pullback of rational functions along a morphism between integral closed substacks

Shared restricted-morphism form of `StackFunctionFieldPullback`: for integral closed substacks
`W` of `S` and `Z` of `T` over a separated, quasi-compact, locally Noetherian base scheme `B`,
a morphism `g : Z ⟶ W` over `B`, and a ring homomorphism `ψ : κ(W) ⟶ κ(Z)` of function fields,
`SubstackFunctionFieldPullback` records that `ψ` is read as the pullback along `g` on a common
dominant chart into the selected coarse dense affine opens. This is supplied chart data only (a
predicate, not a constructed map).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `S` and `T` be stacks over a separated, quasi-compact, locally Noetherian scheme `B`,
`W` and `Z` integral closed substacks of `S` and `T`, `g : Z ⟶ W` a morphism over `B` and
`ψ : κ(W) ⟶ κ(Z)` a ring homomorphism of their function fields. `ψ` is the pullback of rational
functions along `g` if there are a morphism `c : M_Z ⟶ M_W` over `B` of the selected coarse
spaces such that `π_Z` followed by `c` is isomorphic to `g` followed by `π_W`, and a scheme `U`
with an open immersion `i : U ⟶ V_Z` of dense range and a morphism `j : U ⟶ V_W` into the
selected dense affine opens, with `c ∘ j_Z ∘ i = j_W ∘ j`, `U` integral, `i` and `j` dominant,
and `i^* (ψ x) = j^* x` for every `x ∈ κ(W)`, where `i^*` and `j^*` are the scheme pullbacks
`Scheme.Hom.functionFieldMap`. -/
@[blueprint "def.stack_layer.users.concepts.substack_function_field_pullback"]
def SubstackFunctionFieldPullback {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (S T : StackOver B)
    (W : IntegralClosedSubstack S) (Z : IntegralClosedSubstack T)
    (g : StackOver.Hom (Z.W.toStackOver T) (W.W.toStackOver S))
    (ψ : substackFunctionField S W →+* substackFunctionField T Z) : Prop :=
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
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (ψ x) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x)

end HodgeAtoms.Stack.IntegralSubstack
