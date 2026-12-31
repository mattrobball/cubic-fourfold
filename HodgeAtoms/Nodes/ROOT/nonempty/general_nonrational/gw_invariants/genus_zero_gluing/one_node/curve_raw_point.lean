module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
set_option quotPrecheck false in
/-- The map to `Y` of the stable map `z`. -/
local notation "target(" Y "," n "," β "," z ")" =>
  (CoGrothendieck.fiber ((stableMapFamily Y n β).obj z)).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap Y) ((stableMapFamily Y n β).obj z).base.hom

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => (stableMapDMRealization Y n β).X
local notation "U(" T ")" => twoFibreProductStack (T).p (T).q
local notation "π(" T ")" => TauCeti.Stack.twoFiberProduct.fst.{1,0} (T).p (T).q
local notation "Cell(" X "," Y ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory (F := StackInGroupoids.toSchPseudofunctor X)
    (G := StackInGroupoids.toSchPseudofunctor Y)) f g
local notation "ob(" X "," S ")" => (StackInGroupoids.toSchPseudofunctor X).obj ⟨op S⟩
local notation "at(" S "," w ")" => CoGrothendieck.mk S w

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
  (T : PrestableTheory Y n β) (m : CurveStackModel n T.q T.theory.b)
local notation "K" => stableMapCurve Y n β
local notation "SS(" p ")" => SectionStack K stableMapCurveBase stableMapCurve_isPullback p
local notation "pt(" m "," S "," w ")" => (CurveStackModel.point m T.p S w).hom
local notation "om(" m "," z ")" => CurveStackModel.family m (fib[T.p,⟨op (CoGrothendieck.base z)⟩].obj (CoGrothendieck.fiber z))

@[blueprint "HodgeAtoms.Stack.curveModelRawPoint"]
theorem curveModelRawPoint
    (P : StableMapMarkedCotangentPresentation Y n β T.theory.hM)
    (A : SS(P.π)) (ha : letI := degreeStableMapProperty_isClosed Y n β
                       ∀ (T : Scheme.{0}) (g : T ⟶ Spec (.of ℂ))
        (η : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) (u : P.U.toSchPseudofunctor.obj ⟨op T⟩)
        (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩)
        (_ : (P.eU.app ⟨op T⟩).toFunctor.obj ((inclFibre (F := (tautologicalCurve Y n β).1) T g).obj x) ≅
          ULiftHom.objUp.{1,1} u)
        (φ : @Iso ((degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk g)⟩) _
          (ULiftHom.objDown.{1,1} x.fst) η)
        (r : T ⟶ η.obj.of.obj.curve.total)
        (_ : r = yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫ φ.hom.hom.iso.hom.hom.curve.hom),
        let m : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op T⟩ := (inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) T g).obj η
        ∃ α : m ≅ (P.π.app ⟨op T⟩).toFunctor.obj u,
          (show T ⟶ (stableMapCurve Y n β).obj at(T,m) from r) ≫
            (stableMapCurve Y n β).map ((CoGrothendieck.ι _ T).map α.hom) = (A.point at(T,u)).1)
    (B : SS(π(T))) (l : StackInGroupoids.Hom U(T) P.U)
    (S : Scheme.{0}) (w : ob(U(T),S))
    (α : w.fst ≅ fib[P.π,⟨op S⟩].obj (fib[l,⟨op S⟩].obj w))
    (hα : (B.point at(S,w)).1 ≫ (K).map ((CoGrothendieck.ι _ S).map α.hom) =
          (A.point at(S,fib[l,⟨op S⟩].obj w)).1)
    (hw :
      ∃ (g : S ⟶ Spec (.of ℂ)) (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩),
        Nonempty ((P.eU.app ⟨op S⟩).toFunctor.obj
          ((inclFibre (F := (tautologicalCurve Y n β).1) S g).obj x) ≅
            ULiftHom.objUp.{1,1} (fib[l,⟨op S⟩].obj w)) ∧
        Nonempty ((fib[m.c,⟨op S⟩].obj w.snd) ≅ (show (curvePseudofunctor n).obj ⟨op S⟩ from x.snd)) ∧
        (fib[T.theory.F,⟨op S⟩].obj w).down.as =
          yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
            x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap g) :
    (fib[T.theory.F,⟨op S⟩].obj w).down.as = (B.point at(S,w)).1 ≫ target(Y,n,β,at(S,w.fst)) ∧
    ∀ j : Fin n, pt(m,S,w) = ((om(m,at(S,w.fst))).marking j).hom →
      (B.point at(S,w)).1 = (stableMapCurveMark j at(S,w.fst)).1 := by
  obtain ⟨g, x, ⟨heu⟩, ⟨hisoC⟩, hF⟩ := hw
  letI := degreeStableMapProperty_isClosed Y n β
  obtain ⟨α0, hα0⟩ := ha S g (ULiftHom.objDown.{1,1} x.fst) (fib[l,⟨op S⟩].obj w) x heu
    (Iso.refl _)
    (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)) (by rw [Iso.refl_hom]; rfl)
  set βiso := α0 ≪≫ α.symm with hβdef
  have htarget_m' : target(Y,n,β,at(S,(inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) S g).obj (ULiftHom.objDown.{1,1} x.fst))) =
      x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap g := rfl
  have htinv : ∀ {z₁ z₂ : CoGrothendieck (stableMapDMRealization Y n β).X.toSchPseudofunctor}
      (f : z₁ ⟶ z₂), (K).map f ≫ target(Y,n,β,z₂) = target(Y,n,β,z₁) := by
    intro z₁ z₂ f
    have h := (markedMapCurveMap_cartesian ((stableMapFamily Y n β).map f)).2.2
    simpa only [Category.assoc] using h
  have hB : (B.point at(S,w)).1 ≫ (K).map ((CoGrothendieck.ι _ S).map βiso.inv) =
      (show S ⟶ (K).obj at(S,(inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) S g).obj (ULiftHom.objDown.{1,1} x.fst)) from
        yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)) := by
    have eβ : βiso.inv = α.hom ≫ α0.inv := by simp [hβdef]
    have hK1 : (K).map ((CoGrothendieck.ι _ S).map βiso.inv) =
        (K).map ((CoGrothendieck.ι _ S).map α.hom) ≫ (K).map ((CoGrothendieck.ι _ S).map α0.inv) := by
      rw [eβ, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    have hK : (K).map ((CoGrothendieck.ι _ S).map α0.hom) ≫ (K).map ((CoGrothendieck.ι _ S).map α0.inv) =
        𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, α0.hom_inv_id,
        CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    calc (B.point at(S,w)).1 ≫ (K).map ((CoGrothendieck.ι _ S).map βiso.inv)
        = ((B.point at(S,w)).1 ≫ (K).map ((CoGrothendieck.ι _ S).map α.hom)) ≫
            (K).map ((CoGrothendieck.ι _ S).map α0.inv) := by
          rw [hK1, Category.assoc]
      _ = ((show S ⟶ (K).obj at(S,(inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) S g).obj (ULiftHom.objDown.{1,1} x.fst)) from
            yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)) ≫
            (K).map ((CoGrothendieck.ι _ S).map α0.hom)) ≫
            (K).map ((CoGrothendieck.ι _ S).map α0.inv) := by
          rw [hα, ← hα0]
      _ = (show S ⟶ (K).obj at(S,(inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) S g).obj (ULiftHom.objDown.{1,1} x.fst)) from
            yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)) := by
          rw [Category.assoc, hK]; exact Category.comp_id _
  have hrt : (show S ⟶ (K).obj at(S,(inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) S g).obj (ULiftHom.objDown.{1,1} x.fst)) from
        yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)) ≫
      target(Y,n,β,at(S,(inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) S g).obj (ULiftHom.objDown.{1,1} x.fst))) =
      yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap g :=
    congrArg _ htarget_m'
  refine ⟨?_, ?_⟩
  · rw [hF]
    calc yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
          x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap g
        = (show S ⟶ (K).obj at(S,(inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) S g).obj (ULiftHom.objDown.{1,1} x.fst)) from
            yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)) ≫
          target(Y,n,β,at(S,(inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) S g).obj (ULiftHom.objDown.{1,1} x.fst))) := hrt.symm
      _ = (B.point at(S,w)).1 ≫ target(Y,n,β,at(S,w.fst)) :=
          (congrArg (· ≫ target(Y,n,β,at(S,(inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) S g).obj (ULiftHom.objDown.{1,1} x.fst)))) hB).symm.trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg ((B.point at(S,w)).1 ≫ ·) (htinv ((CoGrothendieck.ι _ S).map βiso.inv))))
  · intro j hj
    have hmark_fam : ∀ {X Yy : Family n S} (f : X ⟶ Yy) (i : Fin n),
        ((familyOf X).marking i).hom ≫ (familyHom f).left.hom =
          ((familyOf Yy).marking i).hom :=
      fun f i => HodgeAtoms.familyHom_marking_hom f i
    have hpt : pt(m,S,w) =
        (fib[m.c,⟨op S⟩].obj (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w)).val.section_.hom ≫
          (familyHom ((m.comm.inv.as.app ⟨op S⟩).toNatTrans.app (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w))).left.hom ≫
            (m.familyMap (((twoFibreProductComm T.p T.q).inv.as.app ⟨op S⟩).toNatTrans.app w)).hom := by
      rw [CurveStackModel.point_eq]; rfl
    have hmark_m' : (stableMapCurveMark j at(S,(inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) S g).obj (ULiftHom.objDown.{1,1} x.fst))).1 =
        x.fst.obj.of.obj.curve.marking j := rfl
    haveI cA : IsIso ((m.comm.inv.as.app ⟨op S⟩).toNatTrans.app (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w)) :=
      ⟨⟨(m.comm.hom.as.app ⟨op S⟩).toNatTrans.app (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w),
        congrArg (fun η => (η.as.app ⟨op S⟩).toNatTrans.app (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w)) m.comm.inv_hom_id,
        congrArg (fun η => (η.as.app ⟨op S⟩).toNatTrans.app (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w)) m.comm.hom_inv_id⟩⟩
    haveI cB : IsIso (((twoFibreProductComm T.p T.q).inv.as.app ⟨op S⟩).toNatTrans.app w) := by
      infer_instance
    haveI fA : IsIso (familyHom ((m.comm.inv.as.app ⟨op S⟩).toNatTrans.app (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w))) :=
      ⟨⟨familyHom (inv ((m.comm.inv.as.app ⟨op S⟩).toNatTrans.app (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w))),
        by rw [← HodgeAtoms.familyHom_comp, IsIso.hom_inv_id, HodgeAtoms.familyHom_id],
        by rw [← HodgeAtoms.familyHom_comp, IsIso.inv_hom_id, HodgeAtoms.familyHom_id]⟩⟩
    haveI ib : IsIso (fib[m.b,⟨op S⟩].map (((twoFibreProductComm T.p T.q).inv.as.app ⟨op S⟩).toNatTrans.app w)) := by
      infer_instance
    haveI fB : IsIso (familyHom (fib[m.b,⟨op S⟩].map (((twoFibreProductComm T.p T.q).inv.as.app ⟨op S⟩).toNatTrans.app w))) :=
      ⟨⟨familyHom (inv (fib[m.b,⟨op S⟩].map (((twoFibreProductComm T.p T.q).inv.as.app ⟨op S⟩).toNatTrans.app w))),
        by rw [← HodgeAtoms.familyHom_comp, IsIso.hom_inv_id, HodgeAtoms.familyHom_id],
        by rw [← HodgeAtoms.familyHom_comp, IsIso.inv_hom_id, HodgeAtoms.familyHom_id]⟩⟩
    haveI lA : IsIso (familyHom ((m.comm.inv.as.app ⟨op S⟩).toNatTrans.app (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w))).left := by
      infer_instance
    haveI lB : IsIso (m.familyMap (((twoFibreProductComm T.p T.q).inv.as.app ⟨op S⟩).toNatTrans.app w)) := by
      infer_instance
    haveI hA : IsIso ((familyHom ((m.comm.inv.as.app ⟨op S⟩).toNatTrans.app (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w))).left).hom := by
      infer_instance
    haveI hB' : IsIso ((m.familyMap (((twoFibreProductComm T.p T.q).inv.as.app ⟨op S⟩).toNatTrans.app w)).hom) := by
      infer_instance
    haveI monoAB : Mono (((familyHom ((m.comm.inv.as.app ⟨op S⟩).toNatTrans.app (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w))).left).hom ≫ ((m.familyMap (((twoFibreProductComm T.p T.q).inv.as.app ⟨op S⟩).toNatTrans.app w)).hom)) := by
      infer_instance
    have hsecX : x.snd.val.section_.hom = ((familyOf x.snd.obj).marking j).hom := by
      have e1 := hmark_fam ((m.comm.inv.as.app ⟨op S⟩).toNatTrans.app (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w)) j
      have e2 := hmark_fam (fib[m.b,⟨op S⟩].map (((twoFibreProductComm T.p T.q).inv.as.app ⟨op S⟩).toNatTrans.app w)) j
      have hmark_c : ((familyOf (fib[m.c,⟨op S⟩].obj (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w)).obj).marking j).hom ≫
          (familyHom ((m.comm.inv.as.app ⟨op S⟩).toNatTrans.app (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w))).left.hom ≫
            (m.familyMap (((twoFibreProductComm T.p T.q).inv.as.app ⟨op S⟩).toNatTrans.app w)).hom =
          ((om(m,at(S,w.fst))).marking j).hom :=
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (m.familyMap (((twoFibreProductComm T.p T.q).inv.as.app ⟨op S⟩).toNatTrans.app w)).hom) e1).trans e2)
      have hsecC : (fib[m.c,⟨op S⟩].obj (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w)).val.section_.hom =
          ((familyOf (fib[m.c,⟨op S⟩].obj (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w)).obj).marking j).hom := by
        rw [hpt] at hj
        exact (cancel_mono _).mp (hj.trans hmark_c.symm)
      have hsec_transfer : (fib[m.c,⟨op S⟩].obj (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w)).val.section_.hom ≫
          (familyHom hisoC.hom.hom).left.hom = x.snd.val.section_.hom :=
        congrArg (fun t => t.section_.hom) hisoC.hom.map_val
      have hmark_transfer : ((familyOf (fib[m.c,⟨op S⟩].obj (fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} T.p T.q),⟨op S⟩].obj w)).obj).marking j).hom ≫
          (familyHom hisoC.hom.hom).left.hom = ((familyOf x.snd.obj).marking j).hom :=
        hmark_fam hisoC.hom.hom j
      rw [← hsec_transfer, hsecC, hmark_transfer]
    have h2' : ((familyOf x.snd.obj).marking j).hom ≫ x.iso.inv.hom.iso.hom.1.left.hom =
        ((((degreeForgetfulMorphism Y n β).app ⟨op (Over.mk g)⟩).toFunctor.obj x.fst).obj.of.marking j).hom := by
      show (((((Pseudofunctor.StrongTrans.vcomp (liftStrongTrans ((universalPrestableCurve n).projectionOver (Spec (.of ℂ)))) (markedCurveStackLiftToFamilies n (Spec (.of ℂ)))).app ⟨op (Over.mk g)⟩).toFunctor.obj x.snd).obj.of).marking j).hom ≫ x.iso.inv.hom.iso.hom.1.left.hom =
        ((((degreeForgetfulMorphism Y n β).app ⟨op (Over.mk g)⟩).toFunctor.obj x.fst).obj.of.marking j).hom
      exact congrArg (fun t => t.hom) ((x.iso.inv.hom.iso.hom).2 j)
    have hr_mark : (show S ⟶ (K).obj at(S,(inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) S g).obj (ULiftHom.objDown.{1,1} x.fst)) from
          yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom)) =
        (stableMapCurveMark j at(S,(inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory) S g).obj (ULiftHom.objDown.{1,1} x.fst))).1 := by
      rw [hmark_m']
      simp only [hsecX]
      have hcod : (((degreeForgetfulMorphism Y n β).app ⟨op (Over.mk g)⟩).toFunctor.obj x.fst).obj.of =
          MarkedCurveFamily.ofPointed (x.fst.obj.of.obj.curve) :=
        HodgeAtoms.Stack.forgetfulMorphismOn_app_obj_of _ _ _
      have hstep3 : yoneda.preimage ((((degreeForgetfulMorphism Y n β).app ⟨op (Over.mk g)⟩).toFunctor.obj x.fst).obj.of.marking j).hom =
          x.fst.obj.of.obj.curve.marking j := by
        show yoneda.preimage (((MarkedCurveFamily.ofPointed (x.fst.obj.of.obj.curve)).marking j).hom) =
          x.fst.obj.of.obj.curve.marking j
        simp [MarkedCurveFamily.ofPointed]
      exact (congrArg yoneda.preimage h2').trans hstep3
    have hnat := stableMapCurveMark_natural j ((CoGrothendieck.ι _ S).map βiso.inv)
    have hιbase : ((CoGrothendieck.ι _ S).map βiso.inv).base = 𝟙 S := by simp [CoGrothendieck.ι_map_base]
    rw [hιbase] at hnat
    haveI : IsIso βiso.inv := by infer_instance
    haveI : IsIso ((CoGrothendieck.ι _ S).map βiso.inv) := by infer_instance
    haveI : IsIso ((K).map ((CoGrothendieck.ι _ S).map βiso.inv)) :=
      ((K).mapIso ((CoGrothendieck.ι _ S).mapIso βiso)).isIso_inv
    haveI : Mono ((K).map ((CoGrothendieck.ι _ S).map βiso.inv)) := by infer_instance
    apply (cancel_mono ((K).map ((CoGrothendieck.ι _ S).map βiso.inv))).mp
    rw [hB, hr_mark]
    exact (Category.id_comp _).symm.trans hnat.symm

end HodgeAtoms.Stack
