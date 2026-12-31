module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Paste two specified squares, retaining the precise composite cell. -/
theorem exists_pastedSquareAt {A A' B C C' D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    {mA : StackInGroupoids.Hom A' A} {left' : StackInGroupoids.Hom A' C'}
    {mC : StackInGroupoids.Hom C' C}
    (sq₁ : TwoCartesianSquareAt right bottom top left)
    (sq₂ : TwoCartesianSquareAt left mC mA left') :
    ∃ outer : TwoCartesianSquareAt right (mC.vcomp bottom) (mA.vcomp top) left',
      cartesianSquareCell outer =
        Pseudofunctor.StrongTrans.associator mA top right ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mA (cartesianSquareCell sq₁) ≪≫
        (Pseudofunctor.StrongTrans.associator mA left bottom).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) bottom ≪≫
        Pseudofunctor.StrongTrans.associator left' mC bottom := by
  classical
  rw [← TwoCartesianSquareAt.mk_eq sq₁, ← TwoCartesianSquareAt.mk_eq sq₂]
  suffices ∀ (R : TwoCartesianSquare right bottom) (ha : R.apex = A.toSchPseudofunctor)
      (hf : HEq R.fst top) (hs : HEq R.snd left)
      (S : TwoCartesianSquare left mC) (hb : S.apex = A'.toSchPseudofunctor)
      (hi : HEq S.fst mA) (hj : HEq S.snd left'),
      ∃ outer : TwoCartesianSquareAt right (mC.vcomp bottom) (mA.vcomp top) left',
        cartesianSquareCell outer =
          Pseudofunctor.StrongTrans.associator mA top right ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mA
            (TwoCartesianSquareAt.mk R ha hf hs).comm ≪≫
          (Pseudofunctor.StrongTrans.associator mA left bottom).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            (TwoCartesianSquareAt.mk S hb hi hj).comm bottom ≪≫
          Pseudofunctor.StrongTrans.associator left' mC bottom by
    rw [cartesianSquareCell_eq_comm (TwoCartesianSquareAt.mk sq₁.square _ _ _),
      cartesianSquareCell_eq_comm (TwoCartesianSquareAt.mk sq₂.square _ _ _)]
    exact this _ sq₁.apex_eq sq₁.fst_heq sq₁.snd_heq _ sq₂.apex_eq sq₂.fst_heq sq₂.snd_heq
  rintro ⟨hB, hD, _, P, k, l, β, hβ⟩ ha hf hs
  change P = A.toSchPseudofunctor at ha
  subst P
  change HEq k top at hf
  change HEq l left at hs
  cases eq_of_heq hf
  cases eq_of_heq hs
  rintro ⟨_, _, hC', Q, i, j, α, hα⟩ hb hi hj
  change Q = A'.toSchPseudofunctor at hb
  subst Q
  change HEq i mA at hi
  change HEq j left' at hj
  cases eq_of_heq hi
  cases eq_of_heq hj
  rw [TwoCartesianSquareAt.comm_mk_self, TwoCartesianSquareAt.comm_mk_self]
  let cell : @Iso (A'.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((mA.vcomp top).vcomp right) (left'.vcomp (mC.vcomp bottom)) :=
    Pseudofunctor.StrongTrans.associator mA top right ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) mA β ≪≫
      (Pseudofunctor.StrongTrans.associator mA left bottom).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) α bottom ≪≫
      Pseudofunctor.StrongTrans.associator left' mC bottom
  refine ⟨TwoCartesianSquareAt.mk {
    isGroupoidValued_source := hB
    isGroupoidValued_target := hD
    isGroupoidValued_base := hC'
    apex := A'.toSchPseudofunctor
    fst := mA.vcomp top
    snd := left'
    comm := cell
    isEquivalence := fun b => ?_ } rfl HEq.rfl HEq.rfl, ?_⟩
  all_goals try rw [cartesianSquareCell_eq_comm, TwoCartesianSquareAt.comm_mk_self]
  let t := LocallyDiscrete.mk b
  let a := (mA.app t).toFunctor
  let u := (left'.app t).toFunctor
  let p := (left.app t).toFunctor
  let c := (mC.app t).toFunctor
  let d := (top.app t).toFunctor
  let f := (right.app t).toFunctor
  let g := (bottom.app t).toFunctor
  let αt : a ⋙ p ≅ u ⋙ c := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α t)
  let βt : d ⋙ f ≅ p ⋙ g := Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp β t)
  let cellt : (a ⋙ d) ⋙ f ≅ u ⋙ (c ⋙ g) :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell t)
  change (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison (a ⋙ d) u f (c ⋙ g) cellt).IsEquivalence
  have : (Stacks.CategoryTheory.Limits.CategoricalPullback.squareComparison d p f g βt).IsEquivalence :=
    hβ b
  have heq : cellt = Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller a u p c αt d f g βt := by
    ext x
    simp only [cellt, αt, βt, Stacks.CategoryTheory.Limits.CategoricalPullback.pasteFiller,
      NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
    erw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom,
      Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    change ((Pseudofunctor.StrongTrans.associator mA top right).hom.as.app t ≫
      mA.app t ◁ β.hom.as.app t ≫
      (Pseudofunctor.StrongTrans.associator mA left bottom).inv.as.app t ≫
      α.hom.as.app t ▷ bottom.app t ≫
      (Pseudofunctor.StrongTrans.associator left' mC bottom).hom.as.app t).toNatTrans.app x = _
    repeat' erw [Cat.Hom₂.comp_app]
    have htopAssoc :
        ((Pseudofunctor.StrongTrans.associator mA top right).hom.as.app t).toNatTrans.app x =
          𝟙 ((right.app t).toFunctor.obj ((top.app t).toFunctor.obj (a.obj x))) := by
      change (Bicategory.associator (mA.app t) (top.app t) (right.app t)).hom.toNatTrans.app x = _
      exact Cat.associator_hom_app _ _ _ x
    have hmiddleAssoc :
        ((Pseudofunctor.StrongTrans.associator mA left bottom).inv.as.app t).toNatTrans.app x =
          𝟙 (g.obj (p.obj (a.obj x))) := by
      change (Bicategory.associator (mA.app t) (left.app t) (bottom.app t)).inv.toNatTrans.app x = _
      exact Cat.associator_inv_app _ _ _ x
    have hbottomAssoc :
        ((Pseudofunctor.StrongTrans.associator left' mC bottom).hom.as.app t).toNatTrans.app x =
          𝟙 (g.obj (c.obj (u.obj x))) := by
      change (Bicategory.associator (left'.app t) (mC.app t) (bottom.app t)).hom.toNatTrans.app x = _
      exact Cat.associator_hom_app _ _ _ x
    erw [htopAssoc, Cat.whiskerLeft_app, hmiddleAssoc, Cat.whiskerRight_app, hbottomAssoc]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  rw [heq]
  exact (Stacks.CategoryTheory.Limits.CategoricalPullback.isEquivalence_squareComparison_paste_iff
    a u p c αt d f g βt).2 (hα b)

end HodgeAtoms.Stack
