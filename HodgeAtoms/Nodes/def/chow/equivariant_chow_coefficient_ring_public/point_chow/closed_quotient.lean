module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.detection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.integral_lift
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.to_point

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.fppf_lifts
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.full_action
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.unit_labels
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.closed_immersion_image
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.quotientClosedImmersion
import HodgeAtoms.Nodes.Concepts.closed_substack_eq_of_pointwise
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Test essential image membership after base change by the comparison functor. -/
theorem IsTwoCartesian_essImage_iff {A B X Y : StackInGroupoids.{u}}
    {a : StackInGroupoids.Hom A B} {i : StackInGroupoids.Hom A X}
    {q : StackInGroupoids.Hom B Y} {t : StackInGroupoids.Hom X Y}
    (sq : IsTwoCartesian a i q t) (T : Scheme.{u}) (x : X.toSchPseudofunctor.obj ⟨op T⟩) :
    (∃ b : B.toSchPseudofunctor.obj ⟨op T⟩,
      Nonempty ((q.app ⟨op T⟩).toFunctor.obj b ≅ (t.app ⟨op T⟩).toFunctor.obj x)) ↔
    ∃ y : A.toSchPseudofunctor.obj ⟨op T⟩,
      Nonempty ((i.app ⟨op T⟩).toFunctor.obj y ≅ x) := by
  obtain ⟨cell, hE⟩ := sq.exists_lift_isEquivalence
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} q t a i cell
  let F := (L.app ⟨op T⟩).toFunctor
  constructor
  · rintro ⟨b, ⟨e⟩⟩
    let p : (TauCeti.Stack.twoFiberProduct.{u + 1, u} q t).obj ⟨op T⟩ := ⟨b, x, e⟩
    let _ : F.EssSurj := (hE (op T)).essSurj
    let u := F.objObjPreimageIso p
    exact ⟨F.objPreimage p, ⟨⟨u.hom.snd, u.inv.snd,
      congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd u.hom_inv_id,
      congrArg CategoryTheory.Limits.CategoricalPullback.Hom.snd u.inv_hom_id⟩⟩⟩
  · rintro ⟨y, ⟨e⟩⟩
    exact ⟨(F.obj y).fst, ⟨(F.obj y).iso ≪≫ (t.app ⟨op T⟩).toFunctor.mapIso e⟩⟩

/-- A closed substack of the split torus quotient is the quotient of an equivariant closed substack, compatibly with the inclusions. -/
theorem equivariantClosedSubstackLift
    (U : AffineEquivariantDMStack k r)
    (J : ClosedSubstack (stackActionQuotient Tgrp U.stack U.action).X) :
    ∃ (V : AffineEquivariantDMStack k r) (j : V.action.action ⟶ U.action.action)
      (l : StackOver.Hom (stackActionQuotient Tgrp V.stack V.action)
        (J.toStackOver (stackActionQuotient Tgrp U.stack U.action))),
      IsClosedImmersion (coherentActionUnderlyingMap Tgrp V.stack V.action
        U.stack U.action j).left ∧ l.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (l.left.vcomp (J.inclusionOver _).left) (equivariantQuotientMap V U j)) := by
  obtain ⟨P, C, hp, hi, hc, hu⟩ := equivariantClosedSubstack_unit_criteria U J
  obtain ⟨V, j, hj, hm⟩ := equivariantClosedSubstack_of_actionProperty U P hp hi C hc
  obtain ⟨a, t, sq, ht, hlift⟩ := hu V j
  let f := stackActionQuotientMap Tgrp V.stack U.stack V.action U.action j
  obtain ⟨Z, e, he, heq, hz⟩ := closedSubstack_of_stackClosedImmersion f
    (isClosedImmersion_equivariantQuotientMap j hj)
  have hZ : Z = J := by
    apply closedSubstack_eq_of_fppf_lifts t hlift
    rw [← ht]
    apply closedSubstack_eq_of_pointwise
    intro T x
    exact (Z.mem_inverseImage_iff t T x).trans
      ((hz T.as.unop _).trans ((IsTwoCartesian_essImage_iff sq T.as.unop x).trans
        (hm T.as.unop x).symm))
  subst Z
  exact ⟨V, j, e, hj, he, ⟨eqToIso (congrArg CategoryTheory.Over.Hom.left heq)⟩⟩

end HodgeAtoms.Stack
