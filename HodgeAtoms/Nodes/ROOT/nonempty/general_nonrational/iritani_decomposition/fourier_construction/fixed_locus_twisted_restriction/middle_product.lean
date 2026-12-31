module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack

import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_square_cell
public import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
public import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
public import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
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
theorem isTwoCartesian_paste_cancel_scheme_cell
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
    IsTwoCartesianWithCell botL mid leftL topL cellL.symm := by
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
  let sq : TwoCartesianSquare mid botL := {
    isGroupoidValued_source := fun T => StackInGroupoids.isGroupoid B T
    isGroupoidValued_target := hE
    isGroupoidValued_base := hC
    apex := A.toSchPseudofunctor
    fst := topL
    snd := leftL
    comm := cellL
    isEquivalence := fun b => by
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
          a u p c αt d f g βt).1 hOuterEq }
  obtain ⟨d, ha, hf, hs, hc⟩ := twoCartesianSquare_swap_exact sq
  exact IsTwoCartesianWithCell.of_square d ha hf hs hc

end HodgeAtoms.Stack

namespace HodgeAtoms
open HodgeAtoms.Stack
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
set_option backward.isDefEq.respectTransparency false in
/-- The intermediate product of the first source with the second base
gives the Cartesian comparison with the second source for any specified cell. -/
theorem bigJFixed_middle_product {K : Type} [Field K]
    {W X Y A B D : StackOver (Spec (CommRingCat.of K))}
    (hX : IsAlgebraicStack X.X) (hA : IsAlgebraicStack A.X) (hD : IsAlgebraicStack D.X)
    (x : StackOver.Hom W X) (y : StackOver.Hom W Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (p : StackOver.Hom X A) (q : StackOver.Hom Y B) (k : StackOver.Hom W D)
    (e : (x.left ≫ p.left : St W.X ⟶ St A.X) ≅ k.left ≫ u.left)
    (_f : (y.left ≫ q.left : St W.X ⟶ St B.X) ≅ k.left ≫ v.left) :
    ∃ (C : StackInGroupoids.{0}) (_ : IsAlgebraicStack C)
      (c : St C ⟶ St X.X) (h : St C ⟶ St D.X) (g : St W.X ⟶ St C)
      (η : c ≫ p.left ≅ h ≫ u.left) (gx : g ≫ c ≅ x.left) (gk : g ≫ h ≅ k.left),
      IsTwoCartesianWithCell p.left u.left c h η ∧
      (gx.hom ▷ p.left ≫ e.hom =
        (α_ g c p.left).hom ≫ g ◁ η.hom ≫ (α_ g h u.left).inv ≫ gk.hom ▷ u.left) ∧
      ∀ e' : (y.left ≫ q.left : St W.X ⟶ St B.X) ≅ (g ≫ h) ≫ v.left,
        IsTwoCartesianWithCell q.left (h ≫ v.left) (𝟙 (St W.X) ≫ y.left) g
          ((Bicategory.associator (𝟙 (St W.X)) y.left q.left) ≪≫
            Bicategory.whiskerLeftIso (𝟙 (St W.X)) e' ≪≫
            (Bicategory.associator (𝟙 (St W.X)) (g ≫ h) v.left).symm ≪≫
            Bicategory.whiskerRightIso (Bicategory.leftUnitor (g ≫ h)) v.left ≪≫
            Bicategory.associator g h v.left) := by
  let C := twoFibreProductStack p.left u.left
  let c : St C ⟶ St X.X := TauCeti.Stack.twoFiberProduct.fst.{1,0} p.left u.left
  let h : St C ⟶ St D.X := TauCeti.Stack.twoFiberProduct.snd.{1,0} p.left u.left
  let l := StackOver.twoFibreProductLiftWithCells p u x k e
  let g : St W.X ⟶ St C := l.1.left
  let η : c ≫ p.left ≅ h ≫ u.left := twoFibreProductComm.{0,1} p.left u.left
  obtain ⟨cp, ha, hf, hs, he, _⟩ := stackTwoFibreProductCartesianCell p.left u.left
  refine ⟨C, twoFibreProduct_isAlgebraicStack p.left u.left hX hA hD, c, h, g, η, l.2.1, l.2.2,
    IsTwoCartesianWithCell.of_square (stackTwoFibreProductCartesianSquare p.left u.left) ha (heq_of_eq hf) (heq_of_eq hs) (heq_of_eq he),
    StackOver.twoFibreProductLiftWithCells_comm p u x k e, ?_⟩
  intro e'
  have right : IsTwoCartesian c (h ≫ v.left) X.toBase B.toBase :=
    isTwoCartesian_swap (isTwoCartesian_paste_left (isTwoCartesian_swap uv)
      (isTwoCartesian_swap cp) rfl p.w.symm)
  have outer : IsTwoCartesian (g.vcomp c) (Pseudofunctor.StrongTrans.vcomp (𝟙 (St W.X)) y.left) X.toBase Y.toBase :=
    isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) y.left).symm (Iso.refl _)
      (isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot l.2.1.symm (Iso.refl _) xy)))
  exact isTwoCartesian_paste_cancel_scheme_cell (Spec (CommRingCat.of K))
    (topL := g) (botL := q.left) rfl q.w.symm right outer
    ((Bicategory.associator (𝟙 (St W.X)) y.left q.left) ≪≫
      Bicategory.whiskerLeftIso (𝟙 (St W.X)) e' ≪≫
      (Bicategory.associator (𝟙 (St W.X)) (g ≫ h) v.left).symm ≪≫
      Bicategory.whiskerRightIso (Bicategory.leftUnitor (g ≫ h)) v.left ≪≫
      Bicategory.associator g h v.left).symm

end HodgeAtoms
