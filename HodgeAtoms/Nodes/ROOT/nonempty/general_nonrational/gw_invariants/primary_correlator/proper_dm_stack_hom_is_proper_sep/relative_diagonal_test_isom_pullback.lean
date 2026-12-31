module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_pullback_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The scheme fibre of the relative diagonal is the pullback of the map on Isom spaces
along the section of the target Isom space specified by the test. -/
@[blueprint "relative_diagonal_test_isom_pullback"]
theorem relativeDiagonalTest_isomPullback {X Y : StackInGroupoids.{u}}
    (hX : IsAlgebraicStack X) (hY : IsAlgebraicStack Y) (p : StackInGroupoids.Hom X Y)
    (δ : X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p p)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst p p ≅ 𝟙 X.toSchPseudofunctor)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd p p ≅ 𝟙 X.toSchPseudofunctor)
    (hcompat : eA.hom ▷ p = (α_ δ (TauCeti.Stack.twoFiberProduct.fst p p) p).hom ≫
      δ ◁ (twoFibreProductComm p p).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd p p) p).inv ≫ eB.hom ▷ p)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p p) :
    let a := t ≫ TauCeti.Stack.twoFiberProduct.fst p p
    let b := t ≫ TauCeti.Stack.twoFiberProduct.snd p p
    ∃ (R : SpaceRep δ t) (S : SpaceRep a b) (U : SpaceRep (a ≫ p) (b ≫ p))
      (m : S.isomSpace ⟶ U.isomSpace) (s : yoneda.obj T ⟶ U.isomSpace)
      (i : R.space ⟶ S.isomSpace),
      IsAlgebraicSpace S.isomSpace ∧ m ≫ U.isomToBase = S.isomToBase ∧
        s ≫ U.isomToBase = 𝟙 _ ∧ IsPullback i R.toBase m s := by
  let a := t ≫ TauCeti.Stack.twoFiberProduct.fst p p
  let b := t ≫ TauCeti.Stack.twoFiberProduct.snd p p
  obtain ⟨S, _⟩ := (hX.diagonal T a).2.2 T b
  obtain ⟨U, _⟩ := (hY.diagonal T (a ≫ p)).2.2 T (b ≫ p)
  have hS : IsAlgebraicSpace S.isomSpace :=
    relativeDiagonalTest_isomSpace_algebraic S
  obtain ⟨m, s, R, i, hm, hs, _, _, hpb⟩ :=
    relativeDiagonalTest_isomPullback_core p δ eA eB hcompat T t S U
  exact ⟨R, S, U, m, s, i, hS, hm, hs, hpb⟩

end HodgeAtoms.Stack
