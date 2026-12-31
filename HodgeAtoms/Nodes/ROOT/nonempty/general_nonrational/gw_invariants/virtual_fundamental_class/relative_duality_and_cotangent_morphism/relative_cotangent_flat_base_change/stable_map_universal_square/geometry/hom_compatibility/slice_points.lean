module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.curve_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.retraction
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- An object of the slice extension lifts to the slice over its own map to `S`. -/
theorem exists_sliceLift_over {S : Scheme.{0}} {M₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (iM : M₀ ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension M₀))
    (hM : IsSliceInclusion.{1, 0, 0, 1} M₀ iM) {W : Scheme.{0}}
    (y : (sliceExtension M₀).obj ⟨op W⟩) (k : W ⟶ S) (hk : SliceExtension.g y = k) :
    ∃ u : M₀.obj ⟨op (Over.mk k)⟩, Nonempty ((iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ y) := by
  obtain ⟨k', u, ⟨e⟩⟩ := exists_sliceLift iM hM y
  obtain rfl : k' = k := (sliceLift_base iM hM k' u e).symm.trans hk
  exact ⟨u, ⟨e⟩⟩

variable {S : Scheme.{0}} {n : ℕ}
  (iB : prestableCurveStack n S ⟶
    (Over.forget S).op.toPseudofunctor.comp (sliceExtension (prestableCurveStack n S)))
  (hB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n S) iB)
  (bCurve : sliceExtension (prestableCurveStack n S) ⟶ markedCurveStack n)
  (ib : iB ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft bCurve ≅ 𝟙 (prestableCurveStack n S))

/-- The components of the retraction of the slice inclusion are isomorphisms. -/
theorem isIso_sliceRetraction_app {s : LocallyDiscrete (Over S)ᵒᵖ}
    (w : (prestableCurveStack n S).obj s) : IsIso ((ib.hom.as.app s).toNatTrans.app w) :=
  ⟨(ib.inv.as.app s).toNatTrans.app w,
    congrArg (fun r => (r.as.app s).toNatTrans.app w) ib.hom_inv_id,
    congrArg (fun r => (r.as.app s).toNatTrans.app w) ib.inv_hom_id⟩

include hB ib in
/-- The map to the stack of marked curves is injective on morphisms of the extended stack. -/
theorem sliceCurve_map_injective {W : Scheme.{0}}
    {y y' : (sliceExtension (prestableCurveStack n S)).obj ⟨op W⟩} (f f' : y ⟶ y')
    (h : (bCurve.app ⟨op W⟩).toFunctor.map f = (bCurve.app ⟨op W⟩).toFunctor.map f') :
    f = f' := by
  obtain ⟨w, ⟨c⟩⟩ := exists_sliceLift_over iB hB y (SliceExtension.g y') (SliceExtension.g_eq_of_hom f)
  obtain ⟨w', ⟨c'⟩⟩ := exists_sliceLift_over iB hB y' (SliceExtension.g y') rfl
  let s : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk (SliceExtension.g y'))⟩
  have hf : (iB.app s).toFunctor.Full := sliceInclusion_full iB hB _
  exact map_injective_of_retraction (hi := fun w => isIso_sliceRetraction_app iB bCurve ib w) (iB.app s).toFunctor (bCurve.app ⟨op W⟩).toFunctor
    (fun w => (ib.hom.as.app s).toNatTrans.app w)
    (fun g => (ib.hom.as.app s).toNatTrans.naturality g) c c' f f' h

include hB ib in
/-- The map to the stack of marked curves is surjective on morphisms between objects of the extended
stack over the same map to `S`. -/
theorem exists_sliceCurve_map_eq {W : Scheme.{0}}
    (y y' : (sliceExtension (prestableCurveStack n S)).obj ⟨op W⟩)
    (hg : SliceExtension.g y = SliceExtension.g y')
    (m : (bCurve.app ⟨op W⟩).toFunctor.obj y ⟶ (bCurve.app ⟨op W⟩).toFunctor.obj y') :
    ∃ f : y ⟶ y', (bCurve.app ⟨op W⟩).toFunctor.map f = m := by
  obtain ⟨w, ⟨c⟩⟩ := exists_sliceLift_over iB hB y (SliceExtension.g y') hg
  obtain ⟨w', ⟨c'⟩⟩ := exists_sliceLift_over iB hB y' (SliceExtension.g y') rfl
  let s : LocallyDiscrete (Over S)ᵒᵖ := ⟨op (Over.mk (SliceExtension.g y'))⟩
  exact exists_map_of_retraction (hi := fun w => isIso_sliceRetraction_app iB bCurve ib w) (iB.app s).toFunctor (bCurve.app ⟨op W⟩).toFunctor
    (fun w => (ib.hom.as.app s).toNatTrans.app w)
    (fun g => (ib.hom.as.app s).toNatTrans.naturality g) c c' m

variable {Y : Scheme.{0}} {sY : Y ⟶ S}
  (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
  (p₀ : P.fullsubcategory ⟶ prestableCurveStack n S)
  (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n S ≅ forgetfulMorphismOn P)
  (iM : P.fullsubcategory ⟶
    (Over.forget S).op.toPseudofunctor.comp (sliceExtension P.fullsubcategory))
  (p : sliceExtension P.fullsubcategory ⟶ sliceExtension (prestableCurveStack n S))
  (ip : iM ≫ (Over.forget S).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)

/-- The comparison of the curve of a lift is an isomorphism. -/
theorem isIso_liftCurveComparison {s : LocallyDiscrete (Over S)ᵒᵖ}
    (u : P.fullsubcategory.obj s) : IsIso (liftCurveComparison p₀ iM iB p bCurve ib ip u) := by
  have h1 : IsIso ((ip.hom.as.app s).toNatTrans.app u) :=
    ⟨(ip.inv.as.app s).toNatTrans.app u,
      congrArg (fun r => (r.as.app s).toNatTrans.app u) ip.hom_inv_id,
      congrArg (fun r => (r.as.app s).toNatTrans.app u) ip.inv_hom_id⟩
  have h2 := isIso_sliceRetraction_app iB bCurve ib ((p₀.app s).toFunctor.obj u)
  rw [liftCurveComparison_def]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ (@Functor.map_isIso _ _ _ _ _ _ _ _ h1) h2

variable {T : Scheme.{0}}
  (t : (schemeStack T).toSchPseudofunctor ⟶ sliceExtension (prestableCurveStack n S))
  (x₀ : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩)

include hB in
/-- Two objects of the 2-fibre product over the same `a : W ⟶ T` whose lifts carry the same map to
`Y` are related by a morphism. -/
theorem nonempty_hom_of_liftCurveMap_eq {W : Scheme.{0}} (a : W ⟶ T)
    (z z' : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd)
    (h' : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z'.snd)
    (k : W ⟶ S) (u u' : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst)
    (e' : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u' ≅ z'.fst)
    (heq : liftCurveMap P p₀ mp iM iB p bCurve ib ip t x₀ a z h k u e =
      liftCurveMap P p₀ mp iM iB p bCurve ib ip t x₀ a z' h' k u' e') : Nonempty (z ⟶ z') := by
  rw [liftCurveMap_def, liftCurveMap_def] at heq
  obtain ⟨α, hα⟩ := exists_map_of_testCurveMap_eq P p₀ mp _ (s := ⟨op (Over.mk k)⟩) a u u' _ _ heq
  have hL := isIso_liftCurveComparison iB bCurve ib P p₀ iM p ip (s := ⟨op (Over.mk k)⟩) u'
  have h1 := comparison_comp_map_of_lift (hL := @IsIso.mono_of_iso _ _ _ _ _ hL)
    (p.app ⟨op W⟩).toFunctor (bCurve.app ⟨op W⟩).toFunctor
    (fibreCurveComparison p bCurve t a x₀ z h) (fibreCurveComparison p bCurve t a x₀ z' h') e e'
    ((iM.app ⟨op (Over.mk k)⟩).toFunctor.map α) _ _ _
    (liftCurveComparison_naturality p₀ iM iB p bCurve ib ip (s := ⟨op (Over.mk k)⟩) α) hα
  rw [fibreCurveComparison_def, fibreCurveComparison_def] at h1
  have hN : IsIso (((t ≫ bCurve).naturality a.op.toLoc).inv.toNatTrans.app x₀) :=
    ((Cat.Hom.toNatIso ((t ≫ bCurve).naturality a.op.toLoc)).symm.app x₀).isIso_hom
  exact ⟨⟨_, eqToHom (h.symm.trans h'), fibre_square_of_comparison
    (hN := @IsIso.epi_of_iso _ _ _ _ _ hN) (t.app ⟨op W⟩).toFunctor
    (bCurve.app ⟨op W⟩).toFunctor h h' z.iso z'.iso _
    (((t ≫ bCurve).naturality a.op.toLoc).inv.toNatTrans.app x₀)
    (fun f f' => sliceCurve_map_injective iB hB bCurve ib f f') h1⟩⟩

include hB in
/-- Every map to `Y` attached to a morphism from the restricted family of `t` to the family of a
marked map with the property `P` is the map of a lift of an object of the 2-fibre product. -/
theorem exists_liftCurveMap_eq {W : Scheme.{0}} (a : W ⟶ T)
    (hG : IsGroupoid ((sliceExtension (prestableCurveStack n S)).obj ⟨op W⟩))
    (k : W ⟶ S) (hk : a ≫ SliceExtension.g ((t.app ⟨op T⟩).toFunctor.obj x₀) = k)
    (u : P.fullsubcategory.obj ⟨op (Over.mk k)⟩)
    (m : ((markedCurveStack.{0} n).map a.op.toLoc).toFunctor.obj
        (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj x₀) ⟶
      (p₀.app ⟨op (Over.mk k)⟩).toFunctor.obj u) :
    ∃ (z : CategoricalPullback (p.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
      (h : ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀ = z.snd)
      (e : (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u ≅ z.fst),
      liftCurveMap P p₀ mp iM iB p bCurve ib ip t x₀ a z h k u e =
        testCurveMap P p₀ mp (((t ≫ bCurve).app ⟨op T⟩).toFunctor.obj x₀)
          (s := ⟨op (Over.mk k)⟩) a u m := by
  let d := ((schemeStack T).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj x₀
  let v := (iM.app ⟨op (Over.mk k)⟩).toFunctor.obj u
  have g1 : SliceExtension.g ((p.app ⟨op W⟩).toFunctor.obj v) = k :=
    (SliceExtension.g_eq_of_hom ((ip.hom.as.app ⟨op (Over.mk k)⟩).toNatTrans.app u)).trans
      (sliceLift_base iB hB k _ (Iso.refl _))
  have g2 : SliceExtension.g ((t.app ⟨op W⟩).toFunctor.obj d) = k :=
    (SliceExtension.g_eq_of_hom ((t.naturality a.op.toLoc).hom.toNatTrans.app x₀)).trans
      ((sliceExtension_g_map a _).trans hk)
  have hL := isIso_liftCurveComparison iB bCurve ib P p₀ iM p ip (s := ⟨op (Over.mk k)⟩) u
  let L := liftCurveComparison p₀ iM iB p bCurve ib ip (s := ⟨op (Over.mk k)⟩) u
  let N := (Cat.Hom.toNatIso ((t ≫ bCurve).naturality a.op.toLoc)).app x₀
  obtain ⟨f, hf⟩ := exists_sliceCurve_map_eq iB hB bCurve ib ((t.app ⟨op W⟩).toFunctor.obj d)
    ((p.app ⟨op W⟩).toFunctor.obj v) (g2.trans g1.symm) (N.hom ≫ m ≫ @inv _ _ _ _ L hL)
  have hfi : IsIso f := hG.all_isIso f
  refine ⟨⟨v, d, (@asIso _ _ _ _ f hfi).symm⟩, rfl, Iso.refl _, ?_⟩
  rw [liftCurveMap_def, fibreCurveComparison_def]
  exact congrArg (testCurveMap P p₀ mp _ (s := ⟨op (Over.mk k)⟩) a u)
    (comparison_of_constructed_object (hL := hL) (t.app ⟨op W⟩).toFunctor (p.app ⟨op W⟩).toFunctor
      (bCurve.app ⟨op W⟩).toFunctor N.inv N.hom N.inv_hom_id L m f hf)

end HodgeAtoms.Stack
