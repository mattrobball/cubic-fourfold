module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.detection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.integral_lift
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.to_point

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square

import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_fiberwise_lift.api
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.precomp_equiv_closed_immersion
import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false

private theorem closedActionRestriction_isStack {S : Scheme.{u}} (Y : FppfSliceStack S)
    (P : Y.val.ObjectProperty) [P.IsClosedUnderMapObj] [P.IsClosedUnderIsomorphisms]
    (C : ClosedSubstack (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hc : ∀ (T : Over S) (x : Y.val.obj ⟨op T⟩),
      P.prop ⟨op T⟩ x ↔ C.objects.prop ⟨op T.left⟩ ((inclFibre (F := Y.val) T.left T.hom).obj x)) :
    P.fullsubcategory.IsStack (Scheme.fppfTopology.over S) := by
  let X := (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
  have := Y.property.2
  have := C.isClosedUnderMapObj
  have := C.isClosedUnderIsomorphisms
  have hX : X.toSchPseudofunctor.IsStack Scheme.fppfTopology := X.isStack
  have loc := (SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
    (fun T => X.isGroupoid T.unop) C.objects).mp C.isStack
  apply (SmoothArtin.fullsubcategory_isStack_iff _ Y.property.1 P).mpr
  intro T x R hR h
  apply (hc T x).mpr
  apply loc _ (R.functorPushforward (Over.forget S)) hR
  intro W f hf
  let g : Over.mk (f ≫ T.hom) ⟶ T := Over.homMk f rfl
  have hg : R g := by
    rw [← Sieve.functorPullback_functorPushforward_overForget R]
    exact hf
  exact (hc _ _).mp (h g hg)

private theorem closedSubstack_source_geometry {S : Scheme.{u}} {A X : StackOver S}
    (hX : IsSeparatedDMFiniteType X) (C : ClosedSubstack X.X) (i : StackOver.Hom A X)
    (full : ∀ T, (i.left.app T).toFunctor.Full)
    (faith : ∀ T, (i.left.app T).toFunctor.Faithful)
    (mem : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
        C.objects.prop ⟨op T⟩ x ↔ ∃ y : A.X.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((i.left.app ⟨op T⟩).toFunctor.obj y ≅ x)) :
    IsSeparatedDMFiniteType A ∧ IsClosedImmersion i.left := by
  have h : ∀ T (w : A.X.toSchPseudofunctor.obj T),
      C.objects.prop T ((i.left.app T).toFunctor.obj w) :=
    fun T w => (mem T.as.unop _).mpr ⟨w, ⟨Iso.refl _⟩⟩
  let e := C.liftOverStack i h
  have he := C.liftOverStack_isFiberwiseEquiv i h full faith
    (fun T x => (mem T.as.unop x).mp)
  obtain ⟨e', he', _, _⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  refine ⟨isSeparatedDMFiniteType_of_isFiberwiseEquiv e' he'
    (isSeparatedDMFiniteType_closedSubstack X hX C), ?_⟩
  rw [← C.liftOverStack_comp i h]
  exact IsClosedImmersion.precomp_fiberwiseEquiv e.left he _ C.isClosedImmersion

private theorem closedActionRestriction_image {S : Scheme.{u}} (X Y : FppfSliceStack S)
    (C : ClosedSubstack (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (α : X.val ⟶ Y.val)
    (f : StackOver.Hom (StackOver.ofSlice X.val X.property.1 X.property.2)
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2))
    (e : Pseudofunctor.CoGrothendieck.map f.left ⋙ sliceExtensionTotalComparison Y.val ≅
      sliceExtensionTotalComparison X.val ⋙ Pseudofunctor.CoGrothendieck.map α)
    (he : ∀ w, (Pseudofunctor.CoGrothendieck.forget Y.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison X.val).obj w).base) (e.hom.app w))
    (hc : ∀ (U : Over S) (x : Y.val.obj ⟨op U⟩),
      C.objects.prop ⟨op U.left⟩ ((inclFibre (F := Y.val) U.left U.hom).obj x) ↔
        ∃ y, (α.app ⟨op U⟩).toFunctor.obj y = x)
    (T : Scheme.{u}) (x : (sliceExtension Y.val).obj ⟨op T⟩) :
    C.objects.prop ⟨op T⟩ x ↔ ∃ y : (sliceExtension X.val).obj ⟨op T⟩,
      Nonempty ((f.left.app ⟨op T⟩).toFunctor.obj y ≅ x) := by
  constructor
  · intro hx
    let g := SliceExtension.g x
    let z : Y.val.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq x).symm ▸ x.1.fiber
    have hz : SliceExtension.mk g z = x := SliceExtension.mk_eta x
    rw [← hz] at hx ⊢
    obtain ⟨y, hy⟩ := (hc (Over.mk g) z).mp hx
    rw [← hy]
    exact ⟨SliceExtension.mk g y, ofSlice_iso_fiber_of_total_eq _ _ _ _ α f e he
      (SliceExtension.mk g y) g _ rfl⟩
  · rintro ⟨y, ⟨i⟩⟩
    let g := SliceExtension.g y
    let z : X.val.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq y).symm ▸ y.1.fiber
    have hz : SliceExtension.mk g z = y := SliceExtension.mk_eta y
    let w := (α.app ⟨op (Over.mk g)⟩).toFunctor.obj z
    obtain ⟨j⟩ := ofSlice_iso_fiber_of_total_eq _ _ _ _ α f e he
      (SliceExtension.mk g z) g w rfl
    exact (C.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩).of_iso
      (j.symm ≪≫ (f.left.app ⟨op T⟩).toFunctor.mapIso (eqToIso hz) ≪≫ i)
      ((hc (Over.mk g) w).mpr ⟨z, rfl⟩)

/-- A replete restriction-stable property of the labelled action whose unit restriction defines a closed substack gives an equivariant closed immersion with that essential image. -/
theorem equivariantClosedSubstack_of_actionProperty
    (U : AffineEquivariantDMStack k r)
    (P : U.action.action.ObjectProperty)
    (hp : P.IsClosedUnderMapObj) (hi : P.IsClosedUnderIsomorphisms)
    (C : ClosedSubstack U.toStackOver.X)
    (hc : ∀ (T : Over (Spec (CommRingCat.of k))) (x : U.stack.val.obj ⟨op T⟩),
      P.prop ((yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor.obj ⟨op T⟩)
        (cast (congrArg (fun F : Pseudofunctor (LocallyDiscrete
          (Over (Spec (CommRingCat.of k)))ᵒᵖ) Cat.{u, u + 1} => ↥(F.obj ⟨op T⟩))
          U.action.restrict.symm) x) ↔
      C.objects.prop ⟨op T.left⟩ ((inclFibre (F := U.stack.val) T.left T.hom).obj x)) :
    ∃ (V : AffineEquivariantDMStack k r) (j : V.action.action ⟶ U.action.action),
      let i := (coherentActionUnderlyingMap Tgrp V.stack V.action U.stack U.action j).left
      IsClosedImmersion i ∧
      ∀ (T : Scheme.{u}) (x : U.toStackOver.X.toSchPseudofunctor.obj ⟨op T⟩),
        C.objects.prop ⟨op T⟩ x ↔ ∃ y : V.toStackOver.X.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((i.app ⟨op T⟩).toFunctor.obj y ≅ x) := by
  rcases U with ⟨⟨F, hF⟩, ⟨D, hD⟩, hdm⟩
  change (yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor.comp D = F at hD
  subst F
  let J := (yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor
  let Y : FppfSliceStack (Spec (CommRingCat.of k)) := ⟨J.comp D, hF⟩
  let B : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) Y.val := ⟨D, rfl⟩
  let Q : Y.val.ObjectProperty := ⟨fun T => P.prop (J.obj T)⟩
  have hQ : Q.IsClosedUnderMapObj := ⟨fun x f => hp.map_obj x (J.map f)⟩
  have hQi : Q.IsClosedUnderIsomorphisms :=
    ⟨fun T => hi.isClosedUnderIsomorphisms (J.obj T)⟩
  have hst := closedActionRestriction_isStack Y Q C hc
  have hg : ∀ T, IsGroupoid (Q.fullsubcategory.obj ⟨T⟩) := by
    intro T
    have := hF.1 T
    change IsGroupoid (Q.prop ⟨T⟩).FullSubcategory
    infer_instance
  let X : FppfSliceStack (Spec (CommRingCat.of k)) := ⟨J.comp P.fullsubcategory, hg, hst⟩
  let A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) X.val := ⟨P.fullsubcategory, rfl⟩
  let i := coherentActionUnderlyingMap Tgrp X A Y B P.ι
  let α : X.val ⟶ Y.val := J.whiskerLeft P.ι
  obtain ⟨e, he⟩ := coherentActionUnderlyingMap_comparison_exists Tgrp X A Y B P.ι
  have full : ∀ T, (α.app ⟨T⟩).toFunctor.Full := fun _ => ObjectProperty.full_ι _
  have faith : ∀ T, (α.app ⟨T⟩).toFunctor.Faithful := fun _ => ObjectProperty.faithful_ι _
  have mem := closedActionRestriction_image X Y C α i e he (by
    intro T x
    refine (hc T x).symm.trans ⟨fun h => ⟨⟨x, h⟩, rfl⟩, ?_⟩
    rintro ⟨y, rfl⟩
    exact y.property)
  obtain ⟨hd, hcl⟩ := closedSubstack_source_geometry hdm C i
    (fun T => ofSlice_map_full _ _ _ _ α full i e T.as)
    (fun T => ofSlice_map_faithful _ _ _ _ α faith i e T.as) mem
  exact ⟨⟨X, A, hd⟩, P.ι, hcl, mem⟩


end HodgeAtoms.Stack
