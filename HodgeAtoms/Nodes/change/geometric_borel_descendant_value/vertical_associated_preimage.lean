module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
public import HodgeAtoms.Nodes.over_tensor_is_pullback
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api

import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.curve_transport
import StacksFrontier.AlgebraicGeometry.Stacks.ChowLemma.ChangeOfBaseSpaceStack
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_groupoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison

public noncomputable section
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

open CategoryTheory Limits Opposite AlgebraicGeometry HodgeAtoms.Stack MonoidalCategory
open SemiCartesianMonoidalCategory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {S B : Scheme.{0}} (U X : Over S) (Y : Over B)
    (cover : (U ⊗ X).left ⟶ Y.left) {n : ℕ}
    (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]

/-- At a given principal coordinate, a preimage on the original target
gives a preimage for every associated family with those chart data. -/
theorem associatedFamilyPreimage {V : Scheme.{0}} (u : V ⟶ U.left)
    (π : U.left ⟶ B) (hsq : IsPullback cover (fst U X).left Y.hom π)
    {x x' : P.fullsubcategory.CoGrothendieck}
    {z z' : (sliceExtension Q.fullsubcategory).obj ⟨op V⟩}
    (hx : x.base.left = V) (hx' : x'.base.left = V)
    (e : x ≅ x') (he : e.hom.base.left = eqToHom (hx.trans hx'.symm)) :
    let chart := fun (a : P.fullsubcategory.CoGrothendieck) (ha : a.base.left = V)
        (b : (sliceExtension Q.fullsubcategory).obj ⟨op V⟩) =>
      let ξ := a.fiber.obj.of.obj
      let ζ := b.val.fiber.obj.of.obj
      let hb : b.val.base.left = V := b.property
      ∃ k : ζ.curve.total ≅ ξ.curve.total,
        k.hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom (hb.trans ha.symm) ∧
        (∀ l, ζ.curve.marking l ≫ k.hom = eqToHom (hb.trans ha.symm) ≫ ξ.curve.marking l) ∧
        ∃ j : ξ.curve.total ⟶ (U ⊗ X).left,
          j ≫ (fst U X).left = ξ.curve.toBase ≫ eqToHom ha ≫ u ∧
          j ≫ (snd U X).left = ξ.map ≫ pullback.fst X.hom a.base.hom ∧
          ζ.map ≫ pullback.fst Y.hom b.val.base.hom = k.hom ≫ j ≫ cover
    chart x hx z → chart x' hx' z' → Nonempty (z ≅ z') := by
  intro chart h h'
  have base (a : P.fullsubcategory.CoGrothendieck) (ha : a.base.left = V)
      (b : (sliceExtension Q.fullsubcategory).obj ⟨op V⟩) (hc : chart a ha b) :
      b.val.base.hom = eqToHom (show b.val.base.left = V from b.property) ≫ u ≫ π := by
    obtain ⟨k,hk,_,j,ju,_,jy⟩ := hc
    let ζ := b.val.fiber.obj.of.obj
    haveI := Flat.epi_of_flat_of_surjective ζ.curve.toBase
    apply (cancel_epi ζ.curve.toBase).mp
    have H := congrArg (fun f => f ≫ Y.hom) jy
    dsimp only at H
    rw [Category.assoc, pullback.condition, ← Category.assoc b.val.fiber.obj.of.obj.map,
      b.val.fiber.obj.of.obj.w, Category.assoc k.hom, Category.assoc j, hsq.w,
      ← Category.assoc j, ju, ← Category.assoc k.hom, ← Category.assoc k.hom, hk, Category.assoc b.val.fiber.obj.of.obj.curve.toBase, eqToHom_trans_assoc] at H
    simpa only [ζ, Category.assoc, eqToHom_trans_assoc] using H
  have hy : z.val.base.left = V := z.property
  have hy' : z'.val.base.left = V := z'.property
  have hw : eqToHom (hy.trans hy'.symm) ≫ z'.val.base.hom = z.val.base.hom := by
    rw [base x hx z h, base x' hx' z' h', eqToHom_trans_assoc]
  have hb := Stacks.CategoryTheory.Over.eq_of_left_eq_eqToHom
    (Over.homMk _ hw : z.val.base ⟶ z'.val.base) (hy.trans hy'.symm) rfl
  obtain ⟨k,hk,hm,j,ju,jx,jy⟩ := h
  obtain ⟨k',hk',hm',j',ju',jx',jy'⟩ := h'
  obtain ⟨l,hl,_⟩ := associatedCurveIso_lift U X Y cover P Q u hx hx' hy hy' hb e he
    k k' hk hk' hm hm' j j' ju ju' jx jx' jy jy'
  have hv : (totalProj Q.fullsubcategory).IsHomLift (𝟙 V) l.hom := by
    apply IsHomLift.of_commsq _ _ _ z.property z'.property
    change l.hom.base.left ≫ _ = _
    rw [hl, Over.eqToHom_left, eqToHom_trans, Category.comp_id]
  have hgpd : IsGroupoid ((sliceExtension Q.fullsubcategory).obj ⟨op V⟩) := by
    apply sliceExtension_isGroupoid
    intro T
    constructor
    intro a b f
    exact (ObjectProperty.isoMk (Q.prop ⟨T⟩) (X := a) (Y := b) (Core.isoMk f.hom.iso)).isIso_hom
  exact ⟨asIso (⟨l.hom,hv⟩ : z ⟶ z')⟩

end HodgeAtoms
