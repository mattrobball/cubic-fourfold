module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.equivalence_over
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "Pt" => (equivariantChowPoint (k := k) r)

/-- The quotient of a diagonal product is the mixed space whenever the second
factor presents the classifying map of the stable pair. -/
theorem exists_mixed_equiv_product_quotient
    (X Y W : AffineEquivariantDMStack k r)
    (p : W.action.action ⟶ X.action.action) (q : W.action.action ⟶ Y.action.action)
    (hs : IsTwoCartesian (equivariantQuotientMap W X p) (equivariantQuotientMap W Y q)
      (equivariantQuotientMap X Pt (equivariantChowToPoint X))
      (equivariantQuotientMap Y Pt (equivariantChowToPoint Y)))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    (e : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom)))
      (stackActionQuotient Tgrp Y.stack Y.action))
    (he : e.left.IsFiberwiseEquiv)
    (cell : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (e.left.vcomp (stackActionQuotientForget Tgrp Y.stack Y.action).left) a.classifying.left) :
    ∃ l : StackOver.Hom (a.mixed (stackActionQuotientForget Tgrp X.stack X.action))
        (stackActionQuotient Tgrp W.stack W.action),
      l.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (l.left.vcomp (equivariantQuotientMap W X p))
        (a.toQuotient (stackActionQuotientForget Tgrp X.stack X.action)).left) := by
  let Q := stackActionQuotient Tgrp X.stack X.action
  let x := stackActionQuotientForget Tgrp X.stack X.action
  let y := stackActionQuotientForget Tgrp Y.stack Y.action
  let t := stackActionQuotientForget Tgrp (Pt).stack (Pt).action
  let f := equivariantQuotientMap X Pt (equivariantChowToPoint X)
  let g := equivariantQuotientMap Y Pt (equivariantChowToPoint Y)
  let u := equivariantQuotientMap W X p
  let w := equivariantQuotientMap W Y q
  let idQ := Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor
  have ht : t.left.IsFiberwiseEquiv :=
    stackActionQuotientForget_point_isFiberwiseEquiv Tgrp (Pt).stack (Pt).action
      (equivariantChowPoint_action (k := k) r)
  obtain ⟨ix⟩ := stackActionQuotientMap_forget_iso Tgrp X.stack (Pt).stack
    X.action (Pt).action (equivariantChowToPoint X)
  obtain ⟨iy⟩ := stackActionQuotientMap_forget_iso Tgrp Y.stack (Pt).stack
    Y.action (Pt).action (equivariantChowToPoint Y)
  have hr : IsTwoCartesian idQ f x.left t.left := by
    let c := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) x.left ≪≫ ix.symm
    refine isTwoCartesian_of_isFiberwiseEquiv (StackInGroupoids.Hom.isFiberwiseEquiv_id Q.X)
      ht c.hom.as ?_
    intro V
    exact ⟨c.inv.as.app V, congrArg (fun m => m.as.app V) c.hom_inv_id,
      congrArg (fun m => m.as.app V) c.inv_hom_id⟩
  have hw : IsTwoCartesian u w x.left y.left :=
    isTwoCartesian_of_iso_top_bot (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) u)
      iy (isTwoCartesian_paste_left hr hs rfl rfl)
  let D := (quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X
  let idD := Pseudofunctor.StrongTrans.id D.toSchPseudofunctor
  have hb : IsTwoCartesian e.left a.classifying.left y.left idD := by
    let c := cell ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) a.classifying.left).symm
    refine isTwoCartesian_of_isFiberwiseEquiv he (StackInGroupoids.Hom.isFiberwiseEquiv_id D)
      c.hom.as ?_
    intro V
    exact ⟨c.inv.as.app V, congrArg (fun m => m.as.app V) c.hom_inv_id,
      congrArg (fun m => m.as.app V) c.inv_hom_id⟩
  let m := StackOver.twoFibreProductSnd x a.classifying
  have hm : IsTwoCartesian m.left (a.toQuotient x).left a.classifying.left x.left :=
    isTwoCartesian_swap (stackTwoFibreProductCartesianCell_isTwoCartesian x.left a.classifying.left)
  have ha : IsTwoCartesian (m.left.vcomp e.left) (a.toQuotient x).left y.left x.left :=
    isTwoCartesian_of_iso_bottom (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) x.left)
      (isTwoCartesian_paste_left hb hm rfl rfl)
  obtain ⟨l, hl, ⟨j, hj⟩, -⟩ := exists_equiv_over_of_isTwoCartesian
    (m.left.vcomp e.left) (a.toQuotient x) w (stackActionQuotientMap Tgrp W.stack X.stack
      W.action X.action p) ha (isTwoCartesian_swap hw)
  exact ⟨l, hl, ⟨Pseudofunctor.StrongTrans.isoMk (fun a => @asIso _ _ _ _ (j.app a) (hj a))
    (fun h => j.naturality h)⟩⟩

end HodgeAtoms.Stack
