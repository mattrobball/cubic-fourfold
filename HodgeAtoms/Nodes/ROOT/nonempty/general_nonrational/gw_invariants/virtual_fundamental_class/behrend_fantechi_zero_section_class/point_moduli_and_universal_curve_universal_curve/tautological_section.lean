module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
public section
open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

variable (Y : SmoothProjectiveComplexVariety) (n : ℕ)
  (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))

set_option backward.isDefEq.respectTransparency false in
/-- The section of the family defined by an object of the tautological curve is a section. -/
theorem section_comp_toBase [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) :
    yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
      x.fst.obj.of.obj.curve.toBase = 𝟙 T.left := by
  apply yoneda.map_injective
  simp only [yoneda.map_comp, yoneda.map_preimage]
  have hid := congrArg InducedCategory.Hom.hom x.snd.val.id
  have hw := congrArg InducedCategory.Hom.hom x.iso.inv.hom.iso.hom.1.w
  rw [Category.assoc]
  rw [show x.iso.inv.hom.iso.hom.1.left.hom ≫
      yoneda.map x.fst.obj.of.obj.curve.toBase =
      (MarkedCurveSections.familyOf x.snd.obj).space.hom.hom from hw]
  exact hid

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of the tautological curve carries the section of its source to that of its
target. -/
theorem section_comp_hom [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (T : Over (Spec (.of ℂ))) {x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩} (φ : x ⟶ y) :
    yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        φ.fst.down.hom.iso.hom.hom.curve.hom =
      yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom) := by
  apply yoneda.map_injective
  simp only [yoneda.map_comp, yoneda.map_preimage]
  let qT := ((degreeForgetfulMorphism Y n β).app ⟨op T⟩).toFunctor
  let piT := ((Pseudofunctor.StrongTrans.vcomp
    (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
    (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).app ⟨op T⟩).toFunctor
  have hw := φ.w'
  have hq : (qT.map φ.fst).hom.iso.hom.1.left.hom =
      yoneda.map φ.fst.down.hom.iso.hom.hom.curve.hom := rfl
  have hL : ((piT.map φ.snd ≫ y.iso.inv).hom.iso.hom).1.left.hom =
      (piT.map φ.snd).hom.iso.hom.1.left.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom := by
    have hc : ((piT.map φ.snd ≫ y.iso.inv).hom.iso.hom).1.left.hom =
        ((piT.map φ.snd).hom.iso.hom ≫ y.iso.inv.hom.iso.hom).1.left.hom := rfl
    rw [hc, MarkedCurveFamily.comp_left_hom]
  have hR : ((x.iso.inv ≫ qT.map φ.fst).hom.iso.hom).1.left.hom =
      x.iso.inv.hom.iso.hom.1.left.hom ≫ (qT.map φ.fst).hom.iso.hom.1.left.hom := by
    have hc : ((x.iso.inv ≫ qT.map φ.fst).hom.iso.hom).1.left.hom =
        (x.iso.inv.hom.iso.hom ≫ (qT.map φ.fst).hom.iso.hom).1.left.hom := rfl
    rw [hc, MarkedCurveFamily.comp_left_hom]
  have hw' : (piT.map φ.snd).hom.iso.hom.1.left.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom =
      x.iso.inv.hom.iso.hom.1.left.hom ≫ yoneda.map φ.fst.down.hom.iso.hom.hom.curve.hom := by
    rw [← hL, ← hq, ← hR, hw]
  have hsecAlg : y.snd.val.section_ =
      x.snd.val.section_ ≫ (MarkedCurveSections.familyHom φ.snd.down.hom).left :=
    congrArg SplitEpi.section_ φ.snd.down.map_val.symm
  have hsec : y.snd.val.section_.hom =
      x.snd.val.section_.hom ≫ (MarkedCurveSections.familyHom φ.snd.down.hom).left.hom := by
    rw [hsecAlg, CategoryTheory.InducedCategory.comp_hom]
  have hfam : (MarkedCurveSections.familyHom φ.snd.down.hom).left.hom =
      (piT.map φ.snd).hom.iso.hom.1.left.hom := rfl
  rw [hsec, hfam]
  conv_rhs => rw [Category.assoc, hw']
  rw [Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The section of the pullback of an object of the tautological curve is the pulled-back
section. -/
theorem section_map [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    {T T' : Over (Spec (.of ℂ))} (f : T' ⟶ T) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) :
    let x' := ((tautologicalCurve Y n β).1.map f.op.toLoc).toFunctor.obj x
    yoneda.preimage (x'.snd.val.section_.hom ≫ x'.iso.inv.hom.iso.hom.1.left.hom) ≫
        pullback.fst x.fst.obj.of.obj.curve.toBase f.left =
      f.left ≫ yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) := by
  intro x'
  let a := f.left
  apply yoneda.map_injective
  simp only [yoneda.map_comp, yoneda.map_preimage, Category.assoc]
  let ξ := x.fst.obj.of.obj
  let q := degreeForgetfulMorphism Y n β
  let π := Pseudofunctor.StrongTrans.vcomp
    (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
    (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))
  let G := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp (markedCurveFamilies.{0} n)
  have hα : x'.iso.inv =
      (π.naturality f.op.toLoc).hom.toNatTrans.app x.snd ≫
        (G.map f.op.toLoc).toFunctor.map x.iso.inv ≫
        (q.naturality f.op.toLoc).inv.toNatTrans.app x.fst := by
    change ((TauCeti.Stack.twoFiberProduct.map q π f.op).obj x).iso.inv = _
    rfl
  have hπ : ((π.naturality f.op.toLoc).hom.toNatTrans.app x.snd).hom.iso.hom.1.left.hom = 𝟙 _ := by
    let S := Spec (.of ℂ)
    let C := universalPrestableCurve.{0} n
    let ρ := C.projectionOver S
    let ι := markedCurveStackLiftToFamilies n S
    have hρ : (ρ.naturality f.op.toLoc).hom = 𝟙 _ := rfl
    have hLeft : (catULift.{1}.mapComp ((C.over S).map f.op.toLoc) (ρ.app ⟨op T'⟩)).inv =
        𝟙 _ := rfl
    have hRight : (catULift.{1}.mapComp (ρ.app ⟨op T⟩)
        (((Over.forget S).op.toPseudofunctor.comp (markedCurveStack.{0} n)).map f.op.toLoc)).hom =
        𝟙 _ := rfl
    have hLift : ((liftStrongTrans.{1} ρ).naturality f.op.toLoc).hom = 𝟙 _ := by
      simp only [liftStrongTrans, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
        hρ, PrelaxFunctor.map₂_id, hLeft, hRight, Category.id_comp]
      exact Category.id_comp _
    change ((((liftStrongTrans.{1} ρ) ≫ ι).naturality f.op.toLoc).hom.toNatTrans.app
      x.snd).hom.iso.hom.1.left.hom = _
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app, hLift, Cat.Hom₂.id_app,
      (ι.app ⟨op T'⟩).toFunctor.map_id, Category.id_comp]
    rfl
  have hq : ((q.naturality f.op.toLoc).inv.toNatTrans.app x.fst).hom.iso.hom.1.left.hom ≫
      yoneda.map (pullback.fst ξ.curve.toBase a) =
      pullback.fst (yoneda.map ξ.curve.toBase) (yoneda.map a) :=
    ((Iso.inv_comp_eq (PreservesPullback.iso yoneda ξ.curve.toBase a)).2
      (PreservesPullback.iso_hom_fst yoneda ξ.curve.toBase a).symm)
  let η := MarkedCurveSections.familyOf (n := n) (T := T.left) x.snd.obj
  have hsec : x'.snd.val.section_.hom ≫ pullback.fst η.space.hom.hom (yoneda.map a) =
      yoneda.map a ≫ x.snd.val.section_.hom := by
    exact SplitEpi.pullback_section_fst _ _
  have hpull : ((G.map f.op.toLoc).toFunctor.map x.iso.inv).hom.iso.hom.1.left.hom ≫
      pullback.fst (yoneda.map ξ.curve.toBase) (yoneda.map a) =
      pullback.fst η.space.hom.hom (yoneda.map a) ≫ x.iso.inv.hom.iso.hom.1.left.hom := by
    exact pullback.lift_fst _ _ _
  have hαUnderlying : x'.iso.inv.hom.iso.hom.1.left.hom =
      ((π.naturality f.op.toLoc).hom.toNatTrans.app x.snd).hom.iso.hom.1.left.hom ≫
        ((G.map f.op.toLoc).toFunctor.map x.iso.inv).hom.iso.hom.1.left.hom ≫
        ((q.naturality f.op.toLoc).inv.toNatTrans.app x.fst).hom.iso.hom.1.left.hom := by
    rw [hα]
    rfl
  change x'.snd.val.section_.hom ≫ x'.iso.inv.hom.iso.hom.1.left.hom ≫
      yoneda.map (pullback.fst ξ.curve.toBase a) =
      yoneda.map a ≫ x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom
  simp only [hαUnderlying, hπ, Category.id_comp, Category.assoc, hq,
    hpull, reassoc_of% hsec]

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of the tautological curve is determined by the morphism of stable maps. -/
theorem hom_eq_of_fst_eq [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (T : Over (Spec (.of ℂ))) {x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩} (φ ψ : x ⟶ y)
    (h : φ.fst = ψ.fst) : φ = ψ := by
  apply CategoricalPullback.hom_ext h
  let piT := ((Pseudofunctor.StrongTrans.vcomp
    (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
    (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).app ⟨op T⟩).toFunctor
  have w : x.iso.hom ≫ piT.map φ.snd = x.iso.hom ≫ piT.map ψ.snd := by
    rw [← φ.w, ← ψ.w, h]
  have h' := (cancel_epi x.iso.hom).mp w
  apply ULift.ext
  apply Functor.Elements.hom_ext
  exact (ShrinkHoms.inverse ((markedCurveFamilies.{0} n).obj ⟨op T.left⟩)).map_injective h'

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of stable maps carrying the section of `x` to the section of `y` lifts to the
tautological curve. -/
theorem exists_hom_of_section [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (T : Over (Spec (.of ℂ))) {x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩}
    (φ : x.fst ⟶ y.fst)
    (h : yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        φ.down.hom.iso.hom.hom.curve.hom =
      yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom)) :
    ∃ ψ : x ⟶ y, ψ.fst = φ := by
  let qT := ((degreeForgetfulMorphism Y n β).app ⟨op T⟩).toFunctor
  let piT := ((Pseudofunctor.StrongTrans.vcomp
    (liftStrongTrans.{1} ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))))
    (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).app ⟨op T⟩).toFunctor
  let F := (markedCurveFamilies.{0} n).obj ⟨op T.left⟩
  let θ : piT.obj x.snd ⟶ piT.obj y.snd := x.iso.inv ≫ qT.map φ ≫ y.iso.hom
  let f : x.snd.obj ⟶ y.snd.obj := (ShrinkHoms.functor.{0} F).map θ
  have hf : (ShrinkHoms.inverse.{0} F).map f = θ := shrinkHoms_inverse_map_functor_map _
  have hfam : (MarkedCurveSections.familyHom f).left.hom = θ.hom.iso.hom.1.left.hom :=
    congrArg (fun k => k.hom.iso.hom.1.left.hom) hf
  have hθ : θ.hom.iso.hom.1.left.hom = x.iso.inv.hom.iso.hom.1.left.hom ≫
      yoneda.map φ.down.hom.iso.hom.hom.curve.hom ≫ y.iso.hom.hom.iso.hom.1.left.hom := by
    have hc : θ.hom.iso.hom.1.left.hom = (x.iso.inv.hom.iso.hom ≫
        (qT.map φ).hom.iso.hom ≫ y.iso.hom.hom.iso.hom).1.left.hom := rfl
    rw [hc, MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.comp_left_hom]
    rfl
  have hyy : y.iso.inv.hom.iso.hom.1.left.hom ≫ y.iso.hom.hom.iso.hom.1.left.hom = 𝟙 _ := by
    rw [← MarkedCurveFamily.comp_left_hom]
    exact congrArg (fun k => k.hom.iso.hom.1.left.hom) y.iso.inv_hom_id
  have h1 := congrArg yoneda.map h
  simp only [yoneda.map_comp, yoneda.map_preimage, Category.assoc] at h1
  have hval : (MarkedCurveSections.sections n T.left).map f x.snd.val = y.snd.val := by
    apply SplitEpi.ext
    apply InducedCategory.hom_ext
    change x.snd.val.section_.hom ≫ (MarkedCurveSections.familyHom f).left.hom = _
    rw [hfam, hθ, reassoc_of% h1, hyy]
    exact Category.comp_id _
  let ψ₂ : x.snd ⟶ y.snd := ULift.up ⟨f, hval⟩
  have hψ : piT.map ψ₂ = θ := hf
  refine ⟨⟨φ, ψ₂, ?_⟩, rfl⟩
  change qT.map φ ≫ y.iso.hom = x.iso.hom ≫ piT.map ψ₂
  rw [hψ]
  exact (Iso.hom_inv_id_assoc x.iso _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Every section of the family of a stable map is the section of an object of the tautological
curve over that stable map. -/
theorem exists_obj_of_section [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (T : Over (Spec (.of ℂ)))
    (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨op T⟩)
    (s : T.left ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left) :
    ∃ (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (e : x.fst ≅ ξ),
      yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        e.hom.down.hom.iso.hom.hom.curve.hom = s := by
  let qT := ((degreeForgetfulMorphism Y n β).app ⟨op T⟩).toFunctor
  let F := (markedCurveFamilies.{0} n).obj ⟨op T.left⟩
  let z : MarkedCurveSections.Curve n T.left :=
    Functor.elementsMk _ ((ShrinkHoms.functor.{0} F).obj (qT.obj ξ))
      { section_ := InducedCategory.Hom.mk (yoneda.map s)
        id := InducedCategory.hom_ext (by
          change yoneda.map s ≫ yoneda.map ξ.obj.of.obj.curve.toBase = 𝟙 _
          rw [← yoneda.map_comp, hs, yoneda.map_id]) }
  let x : (tautologicalCurve Y n β).1.obj ⟨op T⟩ := ⟨ξ, ULiftHom.objUp.{1, 1} z, Iso.refl _⟩
  refine ⟨x, Iso.refl _, ?_⟩
  change yoneda.preimage (yoneda.map s ≫ 𝟙 _) ≫ 𝟙 _ = s
  rw [Category.comp_id, Category.comp_id, yoneda.preimage_map]

set_option backward.isDefEq.respectTransparency false in
/-- The points of the tautological curve over a stable map are the sections of its family of
curves, compatibly with morphisms and with pullback, and the marked sections are the
markings. -/
theorem exists_tautologicalCurve_section [(degreeStableMapProperty Y n β).IsClosedUnderMapObj] :
    ∃ s : ∀ (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        T.left ⟶ x.fst.obj.of.obj.curve.total,
      (∀ T x, s T x ≫ x.fst.obj.of.obj.curve.toBase = 𝟙 T.left) ∧
      (∀ T (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (φ : x ⟶ y),
        s T x ≫ φ.fst.down.hom.iso.hom.hom.curve.hom = s T y) ∧
      (∀ {T T' : Over (Spec (.of ℂ))} (f : T' ⟶ T) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        s T' (((tautologicalCurve Y n β).1.map f.op.toLoc).toFunctor.obj x) ≫
          pullback.fst x.fst.obj.of.obj.curve.toBase f.left = f.left ≫ s T x) ∧
      (∀ T (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (φ ψ : x ⟶ y),
        φ.fst = ψ.fst → φ = ψ) ∧
      (∀ T (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (φ : x.fst ⟶ y.fst),
        s T x ≫ φ.down.hom.iso.hom.hom.curve.hom = s T y → ∃ ψ : x ⟶ y, ψ.fst = φ) ∧
      (∀ T (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨op T⟩)
        (z : T.left ⟶ ξ.obj.of.obj.curve.total), z ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left →
        ∃ (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (e : x.fst ≅ ξ),
          s T x ≫ e.hom.down.hom.iso.hom.hom.curve.hom = z) ∧
      (∀ (i : Fin n) T
        (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨op T⟩),
        s T (((universalSections Y n β i).app ⟨op T⟩).toFunctor.obj ξ) =
          (((universalSections Y n β i).app ⟨op T⟩).toFunctor.obj ξ).fst.obj.of.obj.curve.marking
            i) :=
  ⟨fun _ x => yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom),
    section_comp_toBase Y n β, fun T _ _ φ => section_comp_hom Y n β T φ, section_map Y n β,
    fun T _ _ φ ψ => hom_eq_of_fst_eq Y n β T φ ψ,
    fun T _ _ φ => exists_hom_of_section Y n β T φ, exists_obj_of_section Y n β,
    fun i T ξ => universalSections_extraSection_eq_marking Y n β i T ξ⟩

set_option backward.isDefEq.respectTransparency false in
/-- The universal target morphism takes values in the points of `Y` over the base. -/
theorem exists_universalTargetMorphism_obj [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) :
    ∃ v : T.left ⟶ Y.scheme, v ≫ Y.structureMap = T.hom ∧
      ((universalTargetMorphism Y n β).app ⟨op T⟩).toFunctor.obj x =
        ULift.up (Discrete.mk v) := by
  refine ⟨yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
    x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom, ?_, rfl⟩
  have h := x.fst.obj.of.obj.w
  rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h,
    reassoc_of% (section_comp_toBase Y n β T x)]
  exact Category.id_comp _

set_option backward.isDefEq.respectTransparency false in
/-- Properties of the specific transported section used to evaluate the universal map. -/
theorem tautologicalCurve_section_spec [(degreeStableMapProperty Y n β).IsClosedUnderMapObj] :
    let s := fun (T : Over (Spec (.of ℂ))) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) =>
      yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)
    (∀ T x, s T x ≫ x.fst.obj.of.obj.curve.toBase = 𝟙 T.left) ∧
      (∀ T (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (φ : x ⟶ y),
        s T x ≫ φ.fst.down.hom.iso.hom.hom.curve.hom = s T y) ∧
      (∀ {T T' : Over (Spec (.of ℂ))} (f : T' ⟶ T) (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩),
        s T' (((tautologicalCurve Y n β).1.map f.op.toLoc).toFunctor.obj x) ≫
          pullback.fst x.fst.obj.of.obj.curve.toBase f.left = f.left ≫ s T x) ∧
      (∀ T (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (φ ψ : x ⟶ y),
        φ.fst = ψ.fst → φ = ψ) ∧
      (∀ T (x y : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (φ : x.fst ⟶ y.fst),
        s T x ≫ φ.down.hom.iso.hom.hom.curve.hom = s T y → ∃ ψ : x ⟶ y, ψ.fst = φ) :=
  ⟨section_comp_toBase Y n β, fun T _ _ φ => section_comp_hom Y n β T φ,
    section_map Y n β, fun T _ _ φ ψ => hom_eq_of_fst_eq Y n β T φ ψ,
    fun T _ _ φ => exists_hom_of_section Y n β T φ⟩

end HodgeAtoms.Stack
