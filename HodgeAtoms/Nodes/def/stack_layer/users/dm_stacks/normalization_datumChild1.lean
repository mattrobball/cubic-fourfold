module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_open_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# A function-field isomorphism given by pullback through a birational open

New-layer restatement (stacks over a separated Noetherian base scheme `B`, any universe `u`;
algebraic spaces are TauCeti's `AlgSpace`) of the old `normalizationFieldPullback` (stated there
over `Spec ℂ` at universe 0; nothing in it uses the complex numbers). The pullbacks of rational
functions are TauCeti's `Scheme.Hom.functionFieldMap` (ring maps) in place of the old `ℂ`-algebra
maps; the base is separated and Noetherian because the selected coarse spaces ask for it.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `X`, `S` (the source) and `V` (the birational open) be stacks over a separated Noetherian
scheme `B`, `W` an integral closed substack of `X`, `Z` an integral closed substack of `S`, `ν : S ⟶
W` and `o : V ⟶ W` morphisms over `B`, and `φ : κ(W) ≃ κ(Z)` a ring isomorphism of function fields.
Suppose `Z` is the whole of `S`, `o` is a representable open immersion of separated finite-type
Deligne–Mumford stacks, some continuous map of point spaces induced by `o` (sending a scheme point
of `V` to the corresponding scheme point of `W`) has dense range, and the second projection
`S ×_W V ⟶ V` is an equivalence on the fibre over every scheme. Under these hypotheses, `φ` is the
pullback of rational functions along that second projection if there are schemes `U`, `T`, a
morphism `a : T ⟶ U`, an étale surjective `t : h_U ⟶ S ×_W V`, étale `t_V : h_T ⟶ V` and
`t_Z : h_T ⟶ Z` with `t_V ≅ pr₂ ∘ t ∘ a` and `incl_Z ∘ t_Z ≅ pr₁ ∘ t ∘ a`, `T` integral, and
dominant `g : T ⟶ V_W`, `i : T ⟶ V_Z` into the selected dense affine opens with `π_W ∘ o ∘ t_V ≅
j_W ∘ g` and `π_Z ∘ t_Z ≅ j_Z ∘ i`, such that `i^* (φ x) = g^* x` for every `x ∈ κ(W)`. -/
@[blueprint "def.stack_layer.users.dm_stacks.normalization_datumChild1", irreducible]
def normalizationFieldPullback {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X)
    (source : StackOver B) (sourceWhole : IntegralClosedSubstack source)
    (nu : StackOver.Hom source (W.W.toStackOver X))
    (birationalOpen : StackOver B)
    (birationalOpenMap : StackOver.Hom birationalOpen (W.W.toStackOver X))
    (fieldIso : substackFunctionField X W ≃+* substackFunctionField source sourceWhole) : Prop :=
  let AW := selectedCoarseDenseAffineOpen X W
  let AS := selectedCoarseDenseAffineOpen source sourceWhole
  letI : AlgebraicGeometry.IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties X W).2.2
  letI : AlgebraicGeometry.IsIntegral AS.2.2.1 := (selectedCoarseDenseAffineOpen_properties source sourceWhole).2.2
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points birationalOpen.X) :=
    dmFiniteTypeProperStacks.pointsTopology birationalOpen.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  sourceWhole.W.objects.prop = ⊤ ∧
    dmStackOpenImmersion (W.W.toStackOver X) birationalOpen birationalOpenMap ∧
    (∃ f : dmFiniteTypeProperStacks.points birationalOpen.X →
        dmFiniteTypeProperStacks.points W.W.toStack,
      Continuous f ∧
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) birationalOpen.X) (s : T),
          f (dmFiniteTypeProperStacks.pointOfScheme birationalOpen.X T t s) =
            dmFiniteTypeProperStacks.pointOfScheme W.W.toStack T
              (t.vcomp birationalOpenMap.left) s) ∧
        DenseRange f) ∧
    StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := twoFibreProductStack nu.left birationalOpenMap.left)
      (Y := birationalOpen.X)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nu.left birationalOpenMap.left) ∧
    ∃ (U T : Scheme.{u}) (a : T ⟶ U) (i : T ⟶ AS.2.2.1) (g : T ⟶ AW.2.2.1)
    (_hT : AlgebraicGeometry.IsIntegral T) (_hiDom : IsDominant i) (_hgDom : IsDominant g)
    (tProd : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} nu.left birationalOpenMap.left))
    (_hEt : IsRepresentableWith (HoldsViaSome @Etale) tProd)
    (_hSurj : IsRepresentableWith (HoldsViaSome @Surjective) tProd)
    (tOpen : StackInGroupoids.Hom (schemeStack T) birationalOpen.X)
    (tS : StackInGroupoids.Hom (schemeStack T) sourceWhole.W.toStack),
    IsRepresentableWith (HoldsViaSome @Etale) tOpen ∧
      IsRepresentableWith (HoldsViaSome @Etale) tS ∧
    Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} nu.left birationalOpenMap.left))) tOpen) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (ClosedSubstack.inclusionOver source sourceWhole.W).left)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map a)).vcomp
          (tProd.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} nu.left birationalOpenMap.left)))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (tOpen.vcomp (birationalOpenMap.left.vcomp AW.2.1.left))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map g ≫ AW.2.2.2.1))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp AS.2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i ≫ AS.2.2.2.1))) ∧
      ∀ x : AW.2.2.1.functionField, (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (fieldIso x) = (AlgebraicGeometry.Scheme.Hom.functionFieldMap g) x

end HodgeAtoms.Stack.IntegralSubstack
