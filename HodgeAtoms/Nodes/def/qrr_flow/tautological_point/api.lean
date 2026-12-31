module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.slice_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism.left_eq.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.slice_comparison_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
public import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point
import all HodgeAtoms.Nodes.«def».qrr_flow.tautological_point
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.relabeling_data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_moduli_and_universal_curve_universal_curve.tautological_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_pullback_public.liftFunctorOfFaithful
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Relabeling commutes with the base comparison also for presentations
in which the morphism universes have been lifted. -/
theorem sliceAction_liftedComparison {S : Scheme.{0}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {i : F ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension F)}
    (hi : IsSliceInclusion.{1, 0, 0, 1} F i) (q : F ⟶ F) :
    let P := (Over.forget S).op.toPseudofunctor
    let H := sliceExtension F
    ∀ (j : F.comp catULift.{1} ⟶ P.comp (H.comp catULift.{1}))
      (e : ∀ a, j.app a ≅ (liftStrongTrans.{1} i).app a)
      (_ : ∀ {a b} (f : a ⟶ b),
        (F.comp catULift.{1}).map f ◁ (e b).hom ≫ ((liftStrongTrans.{1} i).naturality f).hom =
          (j.naturality f).hom ≫ (e a).hom ▷ (P.comp (H.comp catULift.{1})).map f),
      Nonempty (j ≫ P.whiskerLeft (liftStrongTrans.{1} (sliceExtensionMap q)) ≅
        liftStrongTrans.{1} q ≫ j) := by
  intro P H j e he
  let Q := sliceExtensionMap q
  obtain ⟨h⟩ := IsCoherentSliceComparison.nonempty_sliceInclusion_iso hi hi q Q
    (sliceMap_isCoherentSliceComparison q)
  obtain ⟨a⟩ := liftStrongTrans_vcomp_iso.{1} i (P.whiskerLeft Q)
  obtain ⟨b⟩ := liftStrongTrans_vcomp_iso.{1} q i
  let j' : F.comp catULift.{1} ⟶ (P.comp H).comp catULift.{1} :=
    { app := j.app
      naturality := j.naturality
      naturality_naturality := j.naturality_naturality
      naturality_id := fun t => by
        have hId : (((P.comp H).comp catULift.{1}).mapId t).hom =
            ((P.comp (H.comp catULift.{1})).mapId t).hom := by
          simp [Pseudofunctor.comp, PrelaxFunctor.map₂Iso]
          rfl
        rw [hId]
        exact j.naturality_id t
      naturality_comp := fun f g => by
        have hComp : (((P.comp H).comp catULift.{1}).mapComp f g).hom =
            ((P.comp (H.comp catULift.{1})).mapComp f g).hom := by
          simp [Pseudofunctor.comp, PrelaxFunctor.map₂Iso]
          rfl
        rw [hComp]
        exact j.naturality_comp f g }
  let l : j' ≅ liftStrongTrans.{1} i := Pseudofunctor.StrongTrans.isoMk e he
  let m := whiskerRightIso l (liftStrongTrans.{1} (P.whiskerLeft Q)) ≪≫
    a.symm ≪≫ liftStrongTransIso h ≪≫ b ≪≫ whiskerLeftIso (liftStrongTrans.{1} q) l.symm
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun t => Pseudofunctor.StrongTrans.isoApp m t) ?_⟩
  intro x y f
  rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  exact m.hom.as.naturality f

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Restriction of evaluation after an absolute action can be computed by
acting first on the slice and then evaluating. -/
theorem sliceAction_comp_target {S : Scheme.{0}}
    {A : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {X Y : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (r : A ⟶ A) (g : X ⟶ X) (f : X ⟶ Y) :
    let P := (Over.forget S).op.toPseudofunctor
    ∀ (i : A ⟶ P.comp (sliceExtension A))
      (e : sliceExtension A ⟶ X.comp catULift.{1})
      (_ : (i ≫ P.whiskerLeft e) ≫ P.whiskerLeft (liftStrongTrans.{1} g) ≅ r ≫ i ≫ P.whiskerLeft e),
      Nonempty (i ≫ P.whiskerLeft (e ≫ liftStrongTrans.{1} (g ≫ f)) ≅
        r ≫ i ≫ P.whiskerLeft (e ≫ liftStrongTrans.{1} f)) := by
  intro P i e hg
  let j := i ≫ P.whiskerLeft e
  let u := liftStrongTrans.{1} f
  let v := liftStrongTrans.{1} g
  let L := i ≫ P.whiskerLeft (e ≫ u)
  obtain ⟨a⟩ := liftStrongTrans_vcomp_iso.{1} g f
  obtain ⟨b⟩ := nonempty_whiskerLeft_iso P a
  let d := whiskerLeftIso i (P.whiskerLeftComp e u) ≪≫ (α_ i (P.whiskerLeft e) (P.whiskerLeft u)).symm
  let w : i ≫ P.whiskerLeft (e ≫ liftStrongTrans.{1} (g ≫ f)) ≅ r ≫ L :=
    whiskerLeftIso i (P.whiskerLeftComp e _) ≪≫ (α_ i (P.whiskerLeft e) _).symm ≪≫
    whiskerLeftIso j (b ≪≫ P.whiskerLeftComp v u) ≪≫
    (α_ j (P.whiskerLeft v) (P.whiskerLeft u)).symm ≪≫
    whiskerRightIso hg (P.whiskerLeft u) ≪≫ (α_ r j (P.whiskerLeft u)) ≪≫
    whiskerLeftIso r d.symm
  exact ⟨w⟩

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

set_option backward.isDefEq.respectTransparency false in
/-- Invariance of the universal target can be tested on the slice, one fiber at a time. -/
theorem StableMapUniversalCurve.relabel_target
    (U : StableMapUniversalCurve Y n β)
    (r : (tautologicalCurve Y n β).1 ⟶ (tautologicalCurve Y n β).1)
    (g : StackInGroupoids.Hom U.curve U.curve)
    (ht : ∀ T, Nonempty ((r ≫ universalTargetMorphism Y n β).app T ≅
      (universalTargetMorphism Y n β).app T)) :
    let P := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    ∀ (i : (tautologicalCurve Y n β).1 ⟶ P.comp (sliceExtension (tautologicalCurve Y n β).1))
      (e : sliceExtension (tautologicalCurve Y n β).1 ⟶ U.curve.toSchPseudofunctor.comp catULift.{1})
      (_ : IsUniversalStableMapTargetAbsoluteLift.onComparison Y n β U.p U.q i e U.f)
      (_ : (i ≫ P.whiskerLeft e) ≫ P.whiskerLeft (liftStrongTrans.{1} g) ≅ r ≫ i ≫ P.whiskerLeft e),
      Nonempty (Cell(U.curve,schemeStack Y.scheme; g.vcomp U.f, U.f)) := by
  intro P i e hc hg
  let L := i ≫ P.whiskerLeft (e ≫ liftStrongTrans.{1} U.f)
  obtain ⟨w⟩ := sliceAction_comp_target r g U.f i e hg
  obtain ⟨l⟩ := ((IsUniversalStableMapTargetAbsoluteLift.onComparison_iff
    Y n β U.p U.q i e U.f).mp hc).1
  obtain ⟨l'⟩ := recast_iso_nonempty (comp_catULift_eq_universalTargetCodomain Y)
    (comp_catULift_eq_universalTargetCodomain Y) L L rfl (universalTargetMorphism Y n β) l
  suffices h : Nonempty (Cell(U.curve,schemeStack Y.scheme; U.f, g.vcomp U.f)) by
    exact ⟨h.some.symm⟩
  refine onComparison_unique_nonempty Y n β U.p U.q i e U.f hc (g.vcomp U.f) ?_
  intro T
  obtain ⟨c⟩ := cast_app_iso_nonempty Y T (r ≫ L)
  obtain ⟨k⟩ := cast_app_comp_iso (comp_catULift_eq_universalTargetCodomain Y) r L T
  obtain ⟨t⟩ := ht T
  have h₁ := Pseudofunctor.StrongTrans.isoApp w T ≪≫ c ≪≫ k
  have h₂ := Pseudofunctor.StrongTrans.isoApp (whiskerLeftIso r l') T ≪≫ t
  exact ⟨h₁ ≪≫ h₂⟩

end HodgeAtoms.Stack


open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

variable (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))

set_option backward.isDefEq.respectTransparency false in
/-- The point returned by the identity comparison lies over the specified
family and recovers the specified extra section. -/
private theorem tautologicalCurvePoint_spec [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (T : (Over (Spec (.of ℂ))))
    (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨op T⟩)
    (s : T.left ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left) :
    let x := tautologicalCurvePoint Y n β T ξ s hs
    x.fst = ξ ∧ (yoneda.preimage ((x).snd.val.section_.hom ≫ (x).iso.inv.hom.iso.hom.1.left.hom)) = s := by
  refine ⟨rfl, ?_⟩
  change yoneda.preimage (yoneda.map s ≫ 𝟙 _) = s
  rw [Category.comp_id, yoneda.preimage_map]

set_option backward.isDefEq.respectTransparency false in
/-- A family isomorphism carrying the extra point to the extra point lifts
to the tautological curve with its prescribed first projection. -/
theorem tautologicalCurve_iso_of_point [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (T : (Over (Spec (.of ℂ)))) (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (e : x.fst ≅ y.fst)
    (h : (yoneda.preimage ((x).snd.val.section_.hom ≫ (x).iso.inv.hom.iso.hom.1.left.hom)) ≫ (e.hom).down.hom.iso.hom.hom.curve.hom = (yoneda.preimage ((y).snd.val.section_.hom ≫ (y).iso.inv.hom.iso.hom.1.left.hom))) : ∃ l : x ≅ y, l.hom.fst = e.hom := by
  obtain ⟨_, _, _, hext, lift⟩ := tautologicalCurve_section_spec Y n β
  have hi : (e.hom).down.hom.iso.hom.hom.curve.hom ≫ (e.inv).down.hom.iso.hom.hom.curve.hom = 𝟙 _ := congrArg (fun f => (f).down.hom.iso.hom.hom.curve.hom) e.hom_inv_id
  obtain ⟨u, hu⟩ := lift T x y e.hom h
  obtain ⟨v, hv⟩ := lift T y x e.inv (by dsimp only; rw [← h, Category.assoc, hi]; exact Category.comp_id _)
  refine ⟨⟨u, v, hext T _ _ _ _ ?_, hext T _ _ _ _ ?_⟩, hu⟩
  · change u.fst ≫ v.fst = 𝟙 _
    rw [hu, hv, e.hom_inv_id]
  · change v.fst ≫ u.fst = 𝟙 _
    rw [hu, hv, e.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
/-- If the fibers of an action on the tautological curve act by relabeling
on the stable map and preserve the extra point, they are equivalences. -/
private theorem tautologicalCurve_relabel_equivalence
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin n)) (T : (Over (Spec (.of ℂ)))) :
    let Q := (((liftStrongTrans.{1} ((markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη))))).app ⟨op T⟩).toFunctor
    let O := fun x : ((tautologicalCurve Y n β).1).obj ⟨op T⟩ => tautologicalCurvePoint Y n β T (Q.obj x.fst)
      ((yoneda.preimage ((x).snd.val.section_.hom ≫ (x).iso.inv.hom.iso.hom.1.left.hom))) ((tautologicalCurve_section_spec Y n β).1 T x)
    ∀ (m : ∀ {x y : ((tautologicalCurve Y n β).1).obj ⟨op T⟩}, (x ⟶ y) → (O x ⟶ O y))
      (hm : ∀ {x y : ((tautologicalCurve Y n β).1).obj ⟨op T⟩} (f : x ⟶ y), (m f).fst = Q.map f.fst)
      (hid : ∀ x, m (𝟙 x) = 𝟙 (O x))
      (hc : ∀ {x y z} (f : x ⟶ y) (g : y ⟶ z), m (f ≫ g) = m f ≫ m g),
      (show ((tautologicalCurve Y n β).1).obj ⟨op T⟩ ⥤ ((tautologicalCurve Y n β).1).obj ⟨op T⟩ from
        { obj := O, map := m, map_id := hid, map_comp := hc }).IsEquivalence := by
  intro Q O m hm hid hc
  obtain ⟨_, hmap, _, hext, lift⟩ := tautologicalCurve_section_spec Y n β
  let C := (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op T⟩
  have hQ : Q.IsEquivalence := by
    have : (((markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη))).app ⟨op T⟩).toFunctor.IsEquivalence :=
      markedMapReindexSlice_isEquivalence _ _ _ σ _
        (fun A η hη => degreeStableMapProperty_reindex Y n β (T := A) η σ.symm hη) T
    have : (ULiftHom.up.{0, 1, 1} (C := C)).IsEquivalence :=
      (ULiftHom.equiv.{0, 1, 1} (C := C)).isEquivalence_functor
    have : (ULiftHom.down.{0, 1, 1} (C := C)).IsEquivalence :=
      (ULiftHom.equiv.{0, 1, 1} (C := C)).isEquivalence_inverse
    change (ULiftHom.down.{0, 1, 1} (C := C) ⋙ (((markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη))).app ⟨op T⟩).toFunctor ⋙
      ULiftHom.up.{0, 1, 1} (C := C)).IsEquivalence
    infer_instance
  have p (x : ((tautologicalCurve Y n β).1).obj ⟨op T⟩) : (yoneda.preimage ((O x).snd.val.section_.hom ≫ (O x).iso.inv.hom.iso.hom.1.left.hom)) = (yoneda.preimage ((x).snd.val.section_.hom ≫ (x).iso.inv.hom.iso.hom.1.left.hom)) :=
    (tautologicalCurvePoint_spec Y n β T _ _ _).2
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro x y f g h
    apply hext T x y f g
    apply Q.map_injective
    exact (hm f).symm.trans ((congrArg (fun z : O x ⟶ O y => z.fst) h).trans (hm g))
  · intro x y f
    change O x ⟶ O y at f
    let v := Q.preimage (X := x.fst) (Y := y.fst) f.fst
    have hv : Q.map v = f.fst := Q.map_preimage _
    have h : (yoneda.preimage ((x).snd.val.section_.hom ≫ (x).iso.inv.hom.iso.hom.1.left.hom)) ≫ (v).down.hom.iso.hom.hom.curve.hom = (yoneda.preimage ((y).snd.val.section_.hom ≫ (y).iso.inv.hom.iso.hom.1.left.hom)) := by
      change (yoneda.preimage ((x).snd.val.section_.hom ≫ (x).iso.inv.hom.iso.hom.1.left.hom)) ≫ (Q.map v).down.hom.iso.hom.hom.curve.hom = (yoneda.preimage ((y).snd.val.section_.hom ≫ (y).iso.inv.hom.iso.hom.1.left.hom))
      rw [hv, ← p x, ← p y]
      exact hmap T _ _ f
    obtain ⟨u, hu⟩ := lift T x y v h
    exact ⟨u, hext T _ _ (m u) f ((hm u).trans ((congrArg Q.map hu).trans hv))⟩
  · intro y
    let ξ := Q.objPreimage y.fst
    let e := Q.objObjPreimageIso y.fst
    let s : T.left ⟶ ξ.obj.of.obj.curve.total := (yoneda.preimage ((y).snd.val.section_.hom ≫ (y).iso.inv.hom.iso.hom.1.left.hom)) ≫ (e.inv).down.hom.iso.hom.hom.curve.hom
    have hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left := by
      have h : (e.inv).down.hom.iso.hom.hom.curve.hom ≫ ξ.obj.of.obj.curve.toBase = y.fst.obj.of.obj.curve.toBase :=
        e.inv.down.hom.iso.hom.hom.curve.hom_comp_toBase
      unfold s
      rw [Category.assoc, h]
      exact (tautologicalCurve_section_spec Y n β).1 T y
    let x := tautologicalCurvePoint Y n β T ξ s hs
    have he : (e.inv).down.hom.iso.hom.hom.curve.hom ≫ (e.hom).down.hom.iso.hom.hom.curve.hom = 𝟙 _ := congrArg (fun f => (f).down.hom.iso.hom.hom.curve.hom) e.inv_hom_id
    obtain ⟨l, _⟩ := tautologicalCurve_iso_of_point Y n β T (O x) y e (by
      have hx : (yoneda.preimage ((x).snd.val.section_.hom ≫ (x).iso.inv.hom.iso.hom.1.left.hom)) = s := (tautologicalCurvePoint_spec Y n β T ξ s hs).2
      rw [p, hx]
      exact (Category.assoc _ _ _).trans ((congrArg ((yoneda.preimage ((y).snd.val.section_.hom ≫ (y).iso.inv.hom.iso.hom.1.left.hom)) ≫ ·) he).trans (Category.comp_id _)))
    exact ⟨x, ⟨l⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- Relabeling the stable map and retaining the extra section commutes with
pullback because the comparison on the pulled-back curve is the identity. -/
private theorem tautologicalCurve_relabel_pullback
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (σ : Equiv.Perm (Fin n)) {a b : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ} (f : a ⟶ b)
    (x : ((tautologicalCurve Y n β).1).obj a) :
    let Q := (liftStrongTrans.{1} ((markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη))))
    let O := fun (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (z : ((tautologicalCurve Y n β).1).obj t) =>
      tautologicalCurvePoint Y n β t.as.unop ((Q.app t).toFunctor.obj z.fst)
        ((yoneda.preimage ((z).snd.val.section_.hom ≫ (z).iso.inv.hom.iso.hom.1.left.hom))) ((tautologicalCurve_section_spec Y n β).1 t.as.unop z)
    ∃ e : O b ((((tautologicalCurve Y n β).1).map f).toFunctor.obj x) ≅ (((tautologicalCurve Y n β).1).map f).toFunctor.obj (O a x),
      e.hom.fst = (Q.naturality f).hom.toNatTrans.app x.fst := by
  intro Q O
  let y := (((tautologicalCurve Y n β).1).map f).toFunctor.obj x
  let z := (((tautologicalCurve Y n β).1).map f).toFunctor.obj (O a x)
  let e := (Cat.Hom.toNatIso (Q.naturality f)).app x.fst
  apply tautologicalCurve_iso_of_point Y n β b.as.unop (O b y) z e
  have h : (e.hom).down.hom.iso.hom.hom.curve.hom = 𝟙 _ := by
    change ((Q.naturality f).hom.toNatTrans.app x.fst).down.hom.iso.hom.hom.curve.hom = _
    rw [liftStrongTrans_naturality_hom_down]
    exact markedMapReindexSliceNatObj_hom_curve_hom Y.structureMap n (degreeStableMapProperty Y n β)
      σ (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη) f x.fst
  have p (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (u : ((tautologicalCurve Y n β).1).obj t) : (yoneda.preimage ((O t u).snd.val.section_.hom ≫ (O t u).iso.inv.hom.iso.hom.1.left.hom)) = (yoneda.preimage ((u).snd.val.section_.hom ≫ (u).iso.inv.hom.iso.hom.1.left.hom)) :=
    (tautologicalCurvePoint_spec Y n β t.as.unop _ _ _).2
  rw [h]
  refine (Category.comp_id _).trans ?_
  rw [p]
  obtain ⟨hb, _, hres, _⟩ := tautologicalCurve_section_spec Y n β
  apply pullback.hom_ext
  · exact (hres f.as.unop x).trans
      ((congrArg (f.as.unop.left ≫ ·) (p a x).symm).trans (hres f.as.unop (O a x)).symm)
  · exact (hb b.as.unop y).trans (hb b.as.unop z).symm

set_option backward.isDefEq.respectTransparency false in
/-- Keep the extra point on the curve of a stable map while relabeling its markings. -/
private noncomputable def tautologicalRelabelFiber (σ : Equiv.Perm (Fin n)) :
    ∀ t, (tautologicalCurve Y n β).1.obj t ⥤ (tautologicalCurve Y n β).1.obj t := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let Q := (liftStrongTrans.{1} ((markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη))))
  have hdata := tautologicalCurve_section_spec Y n β
  have hb := hdata.1
  have hmap := hdata.2.1
  have hext := hdata.2.2.2.1
  have lift := hdata.2.2.2.2
  let O (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (z : ((tautologicalCurve Y n β).1).obj t) :=
    tautologicalCurvePoint Y n β t.as.unop ((Q.app t).toFunctor.obj z.fst)
      ((yoneda.preimage ((z).snd.val.section_.hom ≫ (z).iso.inv.hom.iso.hom.1.left.hom))) (hb t.as.unop z)
  have p (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (u : ((tautologicalCurve Y n β).1).obj t) : (yoneda.preimage ((O t u).snd.val.section_.hom ≫ (O t u).iso.inv.hom.iso.hom.1.left.hom)) = (yoneda.preimage ((u).snd.val.section_.hom ≫ (u).iso.inv.hom.iso.hom.1.left.hom)) :=
    (tautologicalCurvePoint_spec Y n β t.as.unop _ _ _).2
  have ex (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (x y : ((tautologicalCurve Y n β).1).obj t) (f : x ⟶ y) :
      ∃ u : O t x ⟶ O t y, u.fst = (Q.app t).toFunctor.map f.fst := by
    apply lift t.as.unop (O t x) (O t y)
    dsimp only
    rw [p, p]
    exact hmap t.as.unop x y f
  let m := fun t x y f => (ex t x y f).choose
  have hm := fun t x y f => (ex t x y f).choose_spec
  let F (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) : ((tautologicalCurve Y n β).1).obj t ⥤ ((tautologicalCurve Y n β).1).obj t :=
    { obj := O t
      map := fun {x y} => m t x y
      map_id := fun x => hext t.as.unop _ _ _ _ ((hm t x x (𝟙 x)).trans
        ((Q.app t).toFunctor.map_id x.fst))
      map_comp := fun {x y z} f g => hext t.as.unop _ _ _ _ (by
        change (m t x z (f ≫ g)).fst = (m t x y f).fst ≫ (m t y z g).fst
        rw [hm, hm, hm]
        exact (Q.app t).toFunctor.map_comp f.fst g.fst) }
  exact F

set_option backward.isDefEq.respectTransparency false in
/-- Pullback constraint for the functors relabeling points. -/
private noncomputable def tautologicalRelabelCell (σ : Equiv.Perm (Fin n)) :
    let F := tautologicalRelabelFiber Y n β σ
    ∀ {a b} (f : a ⟶ b),
      (tautologicalCurve Y n β).1.map f ≫ (F b).toCatHom ≅ (F a).toCatHom ≫ (tautologicalCurve Y n β).1.map f := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let Q := (liftStrongTrans.{1} ((markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη))))
  have hdata := tautologicalCurve_section_spec Y n β
  have hb := hdata.1
  have hmap := hdata.2.1
  have hext := hdata.2.2.2.1
  have lift := hdata.2.2.2.2
  let O (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (z : ((tautologicalCurve Y n β).1).obj t) :=
    tautologicalCurvePoint Y n β t.as.unop ((Q.app t).toFunctor.obj z.fst)
      ((yoneda.preimage ((z).snd.val.section_.hom ≫ (z).iso.inv.hom.iso.hom.1.left.hom))) (hb t.as.unop z)
  have p (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (u : ((tautologicalCurve Y n β).1).obj t) : (yoneda.preimage ((O t u).snd.val.section_.hom ≫ (O t u).iso.inv.hom.iso.hom.1.left.hom)) = (yoneda.preimage ((u).snd.val.section_.hom ≫ (u).iso.inv.hom.iso.hom.1.left.hom)) :=
    (tautologicalCurvePoint_spec Y n β t.as.unop _ _ _).2
  have ex (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (x y : ((tautologicalCurve Y n β).1).obj t) (f : x ⟶ y) :
      ∃ u : O t x ⟶ O t y, u.fst = (Q.app t).toFunctor.map f.fst := by
    apply lift t.as.unop (O t x) (O t y)
    dsimp only
    rw [p, p]
    exact hmap t.as.unop x y f
  let F := tautologicalRelabelFiber Y n β σ
  have hF (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) {x y : ((tautologicalCurve Y n β).1).obj t} (f : x ⟶ y) :
      ((F t).map f).fst = (Q.app t).toFunctor.map f.fst := (ex t x y f).choose_spec
  let exN := fun (a b : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (f : a ⟶ b) (x : ((tautologicalCurve Y n β).1).obj a) =>
    tautologicalCurve_relabel_pullback Y n β σ f x
  let e := fun a b f x => (exN a b f x).choose
  have he := fun a b f x => (exN a b f x).choose_spec
  let N {a b : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ} (f : a ⟶ b) :
      ((tautologicalCurve Y n β).1).map f ≫ (F b).toCatHom ≅ (F a).toCatHom ≫ ((tautologicalCurve Y n β).1).map f :=
    Cat.Hom.isoMk (NatIso.ofComponents (e a b f) (by
      intro x y u
      apply hext b.as.unop
      change ((F b).map ((((tautologicalCurve Y n β).1).map f).toFunctor.map u)).fst ≫ (e a b f y).hom.fst =
        (e a b f x).hom.fst ≫ ((((tautologicalCurve Y n β).1).map f).toFunctor.map ((F a).map u)).fst
      rw [hF, he, he]
      let B := (degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}
      change _ = _ ≫ (B.map f).toFunctor.map ((F a).map u).fst
      rw [hF]
      exact (Q.naturality f).hom.toNatTrans.naturality u.fst))
  exact fun {_ _} f => N f

set_option backward.isDefEq.respectTransparency false in
/-- Strong action on the tautological curve. -/
private noncomputable def tautologicalRelabel (σ : Equiv.Perm (Fin n)) :
    (tautologicalCurve Y n β).1 ⟶ (tautologicalCurve Y n β).1 := by
  let _ := degreeStableMapProperty_isClosed Y n β
  let Q := (liftStrongTrans.{1} ((markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη))))
  have hdata := tautologicalCurve_section_spec Y n β
  have hb := hdata.1
  have hmap := hdata.2.1
  have hext := hdata.2.2.2.1
  have lift := hdata.2.2.2.2
  let O (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (z : ((tautologicalCurve Y n β).1).obj t) :=
    tautologicalCurvePoint Y n β t.as.unop ((Q.app t).toFunctor.obj z.fst)
      ((yoneda.preimage ((z).snd.val.section_.hom ≫ (z).iso.inv.hom.iso.hom.1.left.hom))) (hb t.as.unop z)
  have p (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (u : ((tautologicalCurve Y n β).1).obj t) : (yoneda.preimage ((O t u).snd.val.section_.hom ≫ (O t u).iso.inv.hom.iso.hom.1.left.hom)) = (yoneda.preimage ((u).snd.val.section_.hom ≫ (u).iso.inv.hom.iso.hom.1.left.hom)) :=
    (tautologicalCurvePoint_spec Y n β t.as.unop _ _ _).2
  have ex (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (x y : ((tautologicalCurve Y n β).1).obj t) (f : x ⟶ y) :
      ∃ u : O t x ⟶ O t y, u.fst = (Q.app t).toFunctor.map f.fst := by
    apply lift t.as.unop (O t x) (O t y)
    dsimp only
    rw [p, p]
    exact hmap t.as.unop x y f
  let F := tautologicalRelabelFiber Y n β σ
  have hF (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) {x y : ((tautologicalCurve Y n β).1).obj t} (f : x ⟶ y) :
      ((F t).map f).fst = (Q.app t).toFunctor.map f.fst := (ex t x y f).choose_spec
  let exN := fun (a b : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (f : a ⟶ b) (x : ((tautologicalCurve Y n β).1).obj a) =>
    tautologicalCurve_relabel_pullback Y n β σ f x
  let e := fun a b f x => (exN a b f x).choose
  have he := fun a b f x => (exN a b f x).choose_spec
  let N {a b : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : a ⟶ b) :=
    tautologicalRelabelCell Y n β σ f
  have hN {a b : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ} (f : a ⟶ b) (x : ((tautologicalCurve Y n β).1).obj a) :
      ((N f).hom.toNatTrans.app x).fst = (Q.naturality f).hom.toNatTrans.app x.fst :=
    he a b f x
  let B := (degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}
  let r : (tautologicalCurve Y n β).1 ⟶ (tautologicalCurve Y n β).1 :=
    { app := fun t => (F t).toCatHom
      naturality := N
      naturality_naturality := fun η => by
        obtain rfl := LocallyDiscrete.eq_of_hom η
        rw [Subsingleton.elim η (𝟙 _), PrelaxFunctor.map₂_id,
          id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
      naturality_id := fun t => cat_strongTrans_nat_id_ext _ _ _ (fun x => by
        apply hext t.as.unop
        change ((N (𝟙 t)).hom.toNatTrans.app x).fst ≫
          (B.mapId t).hom.toNatTrans.app (O t x).fst =
          ((F t).map ((((tautologicalCurve Y n β).1).mapId t).hom.toNatTrans.app x)).fst
        rw [hN, hF]
        exact cat_strongTrans_nat_id_app Q t x.fst)
      naturality_comp := fun {a b c} f g => cat_strongTrans_nat_comp_ext _ _ _ _ _ (fun x => by
        apply hext c.as.unop
        change ((N (f ≫ g)).hom.toNatTrans.app x).fst ≫
          (B.mapComp f g).hom.toNatTrans.app (O a x).fst =
          ((F c).map ((((tautologicalCurve Y n β).1).mapComp f g).hom.toNatTrans.app x)).fst ≫
            ((N g).hom.toNatTrans.app ((((tautologicalCurve Y n β).1).map f).toFunctor.obj x)).fst ≫
            (B.map g).toFunctor.map ((N f).hom.toNatTrans.app x).fst
        rw [hN, hF, hN, hN]
        exact cat_strongTrans_nat_comp_app Q f g x.fst) }
  exact r

set_option backward.isDefEq.respectTransparency false in
/-- Relabeling on the slice acts by fiberwise equivalences of the tautological curve.
It keeps the extra point fixed and induces the specified maps on the first projection. -/
theorem exists_tautologicalCurve_relabel_components (σ : Equiv.Perm (Fin n)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let Q := (liftStrongTrans.{1} ((markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) σ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη))))
    ∃ r : (tautologicalCurve Y n β).1 ⟶ (tautologicalCurve Y n β).1, (∀ a, (r.app a).toFunctor.IsEquivalence) ∧
      (∀ a (x : (tautologicalCurve Y n β).1.obj a),
        let y := (r.app a).toFunctor.obj x
        y.fst = (Q.app a).toFunctor.obj x.fst ∧
        HEq (yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom))
          (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom))) ∧
      (∀ a {x y : (tautologicalCurve Y n β).1.obj a} (f : x ⟶ y),
        HEq ((r.app a).toFunctor.map f).fst ((Q.app a).toFunctor.map f.fst)) ∧
      ∀ {a b} (f : a ⟶ b) (x : (tautologicalCurve Y n β).1.obj a),
        HEq ((r.naturality f).hom.toNatTrans.app x).fst
          ((Q.naturality f).hom.toNatTrans.app x.fst) := by
  let _ := degreeStableMapProperty_isClosed Y n β
  intro Q
  obtain ⟨hb, hmap, _, hext, lift⟩ := tautologicalCurve_section_spec Y n β
  let O (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (z : ((tautologicalCurve Y n β).1).obj t) :=
    tautologicalCurvePoint Y n β t.as.unop ((Q.app t).toFunctor.obj z.fst)
      ((yoneda.preimage ((z).snd.val.section_.hom ≫ (z).iso.inv.hom.iso.hom.1.left.hom))) (hb t.as.unop z)
  have p (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (u : ((tautologicalCurve Y n β).1).obj t) : (yoneda.preimage ((O t u).snd.val.section_.hom ≫ (O t u).iso.inv.hom.iso.hom.1.left.hom)) = (yoneda.preimage ((u).snd.val.section_.hom ≫ (u).iso.inv.hom.iso.hom.1.left.hom)) :=
    (tautologicalCurvePoint_spec Y n β t.as.unop _ _ _).2
  let r := tautologicalRelabel Y n β σ
  let F (t : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) := (r.app t).toFunctor
  let N {a b : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ} (f : a ⟶ b) := r.naturality f
  have ex (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) (x y : ((tautologicalCurve Y n β).1).obj t) (f : x ⟶ y) :
      ∃ u : O t x ⟶ O t y, u.fst = (Q.app t).toFunctor.map f.fst := by
    apply lift t.as.unop (O t x) (O t y)
    dsimp only
    rw [p, p]
    exact hmap t.as.unop x y f
  have hF (t : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ) {x y : ((tautologicalCurve Y n β).1).obj t} (f : x ⟶ y) :
      ((F t).map f).fst = (Q.app t).toFunctor.map f.fst := (ex t x y f).choose_spec
  have hN {a b : LocallyDiscrete ((Over (Spec (.of ℂ))))ᵒᵖ} (f : a ⟶ b) (x : ((tautologicalCurve Y n β).1).obj a) :
      ((N f).hom.toNatTrans.app x).fst = (Q.naturality f).hom.toNatTrans.app x.fst :=
    (tautologicalCurve_relabel_pullback Y n β σ f x).choose_spec
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · intro t
    exact tautologicalCurve_relabel_equivalence Y n β σ t.as.unop
      (fun {x y} => (F t).map (X := x) (Y := y)) (fun f => hF t f) (F t).map_id (F t).map_comp
  · intro a x
    exact ⟨rfl, heq_of_eq (p a x)⟩
  · intro a x y f
    exact heq_of_eq (hF a f)
  · intro a b f x
    exact heq_of_eq (hN f x)

end HodgeAtoms.Stack
