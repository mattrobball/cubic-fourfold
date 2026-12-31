module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack

import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Horizontal cancellation for 2-Cartesian squares of stacks whose common target is
the stack of a scheme. The right square and the outer rectangle are 2-Cartesian, and
the left square is equipped with the specified commutativity iso `cellL`. Fibres of
`h_S` are discrete, so the outer comparison cell agrees with the paste of `cellL` and
the right-hand cell, and the categorical pasting equivalence gives the left square. -/
@[blueprint "is_two_cartesian_paste_cancel_scheme"]
theorem isTwoCartesian_paste_cancel_scheme
    {A B C E F : StackInGroupoids.{u}}
    (S : Scheme.{u})
    {topL : StackInGroupoids.Hom A B} {leftL : StackInGroupoids.Hom A C}
    {mid : StackInGroupoids.Hom B E} {botL : StackInGroupoids.Hom C E}
    {topR : StackInGroupoids.Hom B F}
    {right : StackInGroupoids.Hom F (schemeStack S)}
    {botR : StackInGroupoids.Hom E (schemeStack S)}
    {topO : StackInGroupoids.Hom A F}
    {botO : StackInGroupoids.Hom C (schemeStack S)}
    (htop : topO = topL.vcomp topR) (hbot : botO = botL.vcomp botR)
    (hRight : IsTwoCartesian topR mid right botR)
    (hOuter : IsTwoCartesian topO leftL right botO)
    (cellL : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := A.toSchPseudofunctor) (G := E.toSchPseudofunctor))
      (topL.vcomp mid) (leftL.vcomp botL)) :
    IsTwoCartesian topL leftL mid botL := by
  subst htop
  subst hbot
  classical
  obtain ⟨⟨_, _, hE, P, k, l, β, hβ⟩, hP, hk, hl⟩ := hRight
  change P = B.toSchPseudofunctor at hP
  subst P
  change HEq k topR at hk
  change HEq l mid at hl
  cases eq_of_heq hk
  cases eq_of_heq hl
  obtain ⟨⟨_, _, hC, Q, kO, lO, γ, hγ⟩, hQ, hkO, hlO⟩ := hOuter
  change Q = A.toSchPseudofunctor at hQ
  subst Q
  change HEq kO (topL.vcomp topR) at hkO
  change HEq lO leftL at hlO
  cases eq_of_heq hkO
  cases eq_of_heq hlO
  refine ⟨{
    isGroupoidValued_source := fun T => StackInGroupoids.isGroupoid B T
    isGroupoidValued_target := hE
    isGroupoidValued_base := hC
    apex := A.toSchPseudofunctor
    fst := topL
    snd := leftL
    comm := cellL
    isEquivalence := fun b => ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  let t := LocallyDiscrete.mk b
  have : CategoryTheory.IsDiscrete ((schemeStack S).toSchPseudofunctor.obj t) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  let a := (topL.app t).toFunctor
  let u := (leftL.app t).toFunctor
  let p := (mid.app t).toFunctor
  let c := (botL.app t).toFunctor
  let d := (topR.app t).toFunctor
  let f := (right.app t).toFunctor
  let g := (botR.app t).toFunctor
  let αt : a ⋙ p ≅ u ⋙ c :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cellL t)
  let βt : d ⋙ f ≅ p ⋙ g :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β t)
  let γt := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp γ t)
  change (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison a u p c αt).IsEquivalence
  have : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison d p f g βt).IsEquivalence := hβ b
  have hOuterEq :
      (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (a ⋙ d) u f (c ⋙ g) γt).IsEquivalence :=
    hγ b
  have hcell : γt = Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller a u p c αt d f g βt := by
    apply Iso.ext
    ext x
    exact Subsingleton.elim _ _
  rw [hcell] at hOuterEq
  exact (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_paste_iff
    a u p c αt d f g βt).1 hOuterEq

end HodgeAtoms.Stack
