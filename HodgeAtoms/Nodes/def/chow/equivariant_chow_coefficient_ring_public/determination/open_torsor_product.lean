module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.equivariant_product
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.product_nonempty
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.product_quotient
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.open_torsor
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.mixed_injective
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.good_pair_nonempty
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- A stable pair with positive codimension gives a flat enlargement of the test
whose quotient is the mixed space and whose pullback detects all stable degrees. -/
theorem exists_equivariantOpenTorsorProduct (Z : AffineEquivariantDMStack k r)
    (hZ : Nonempty (GeometricPoint Z.toStackOver.X)) {i : ℤ}
    (b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension)
    (hb : 0 < b.codim) :
    ∃ (U : AffineEquivariantDMStack k r) (p : U.action.action ⟶ Z.action.action)
      (hf : IsFlatMorphismDMStacks
        (coherentActionUnderlyingMap Tgrp U.stack U.action Z.stack Z.action p).left)
      (hd : IsPureRelativeDimensionDMStacks
        (coherentActionUnderlyingMap Tgrp U.stack U.action Z.stack Z.action p).left b.pair.dimension)
      (e : StackOver.Hom (b.mixed (stackActionQuotientForget Tgrp Z.stack Z.action))
        (stackActionQuotient Tgrp U.stack U.action)),
      Nonempty (GeometricPoint U.toStackOver.X) ∧ e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (equivariantQuotientMap U Z p))
        (b.toQuotient (stackActionQuotientForget Tgrp Z.stack Z.action)).left) ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (stackActionQuotientForget Tgrp U.stack U.action).left)
        ((b.toQuotient (stackActionQuotientForget Tgrp Z.stack Z.action)).left.vcomp
          (stackActionQuotientForget Tgrp Z.stack Z.action).left)) ∧
      ∀ j : ℤ, Z.toStackOver.chowDimension - j < (b.codim : ℤ) →
        Function.Injective (equivariantChowFlatPullback U Z p hf b.pair.dimension hd j) := by
  let Pt := equivariantChowPoint (k := k) r
  obtain ⟨Y, eY, heY, ⟨cell⟩, hY, hyf, hyd⟩ :=
    exists_equivariant_open_torsor_over_point b
  obtain ⟨U, p, q, hs, hq⟩ := exists_equivariantDMStack_twoFibreProduct Z Y Pt
    (equivariantChowToPoint Z) (equivariantChowToPoint Y)
  obtain ⟨hf, hd⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hs) hyf hyd
  obtain ⟨e, he, ⟨c⟩⟩ := exists_mixed_equiv_product_quotient Z Y U p q hq b eY heY cell
  have hu : Nonempty (GeometricPoint U.toStackOver.X) := by
    obtain ⟨ePt, hePt⟩ := ofSlice_ofPresheaf_equiv_schemeStack (Over.mk (𝟙 S))
      Pt.stack.property.1 Pt.stack.property.2
      (Classical.choose_spec (equivariantChowPoint_exists (k := k) r)).1
    let B := b.pair.torsorObject.E
    obtain ⟨l, -⟩ := ofSlice_ofPresheaf_equiv_schemeStack B Y.stack.property.1 Y.stack.property.2 hY
    obtain ⟨z⟩ := hZ
    let A := Spec (CommRingCat.of z.K)
    have hn : Nonempty B.left := edidinGrahamGoodPair_openTorsor_nonempty hb b.pair
    exact geometricPoint_nonempty_of_product_over_field
      (coherentActionUnderlyingMap Tgrp U.stack U.action Z.stack Z.action p)
      (coherentActionUnderlyingMap Tgrp U.stack U.action Y.stack Y.action q)
      (coherentActionUnderlyingMap Tgrp Z.stack Z.action Pt.stack Pt.action (equivariantChowToPoint Z))
      (coherentActionUnderlyingMap Tgrp Y.stack Y.action Pt.stack Pt.action (equivariantChowToPoint Y))
      hs ePt hePt (A := A) (B := B.left) default hn.some
      ((z.point.app ⟨op A⟩).toFunctor.obj ⟨⟨𝟙 A⟩⟩)
      ((l.left.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩)
  refine ⟨U, p, hf, hd, e, hu, he, ⟨c⟩, ?_, ?_⟩
  · obtain ⟨w⟩ := stackActionQuotientMap_forget_iso Tgrp U.stack Z.stack U.action Z.action p
    let qZ := (stackActionQuotientForget Tgrp Z.stack Z.action).left
    exact ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e.left w.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) e.left (equivariantQuotientMap U Z p) qZ).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c qZ⟩
  · intro j hj
    let b' : EdidinGrahamStablePair (K := k) r j Z.toStackOver.chowDimension :=
      ⟨b.codim, hj, b.pair, b.classifying, b.classifies⟩
    exact equivariantChowFlatPullback_injective_of_mixed_quotient U Z hu hZ j b' p hf hd e he c

end HodgeAtoms.Stack
