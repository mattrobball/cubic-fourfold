module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_equivalence_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.stable_map_curve_point_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.section_parts.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeForgetfulMorphism_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_projection_iso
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

set_option profiler true in
theorem curveModelSectionPresentation
    {iC : (universalPrestableCurve.{0} n).over (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))))}
    {c₂ : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      (universalPrestableCurve.{0} n).data.curve}
    (hiC : IsSliceInclusion.{1,0,0,1} _ iC)
    (ic₂ : iC ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft c₂ ≅ 𝟙 _)
    (hc : HEq c₂ m.c)
    (hCeq : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) = T.C.toSchPseudofunctor)
    (P : StableMapMarkedCotangentPresentation Y n β T.theory.hM) :
    ∃ l : StackInGroupoids.Hom U(T) P.U, l.IsFiberwiseEquiv ∧ Nonempty (Cell(U(T),M(Y,n,β);π(T),l.vcomp P.π)) ∧
      ∀ (S : Scheme.{0}) (w : ob(U(T),S)),
      ∃ (g : S ⟶ Spec (.of ℂ)) (x : (tautologicalCurve Y n β).1.obj ⟨op (Over.mk g)⟩),
        Nonempty ((P.eU.app ⟨op S⟩).toFunctor.obj
          ((inclFibre (F := (tautologicalCurve Y n β).1) S g).obj x) ≅
            ULiftHom.objUp.{1,1} (fib[l,⟨op S⟩].obj w)) ∧
        Nonempty ((fib[m.c,⟨op S⟩].obj w.snd) ≅ (show (curvePseudofunctor n).obj ⟨op S⟩ from x.snd)) ∧
        (fib[T.theory.F,⟨op S⟩].obj w).down.as =
          yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
            x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap g := by
  let := degreeStableMapProperty_isClosed Y n β
  have castAppObjHEq : ∀ {P1 P2 : SchPseudofunctor.{0}} (e : P1 = P2)
      {Q : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}} (φ : Q ⟶ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp P1)
      (a : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ) (y : Q.obj a),
      HEq (((Eq.rec (motive := fun P _ => Q ⟶ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp P) φ e).app a).toFunctor.obj y)
        ((φ.app a).toFunctor.obj y) := by
    intro P1 P2 e Q φ a y; subst e; exact HEq.rfl
  have isoOfHEqObj : ∀ {P1 P2 : SchPseudofunctor.{0}} (e : P1 = P2) {t : Scheme.{0}}
      {a1 b1 : P1.obj ⟨op t⟩} (i : a1 ≅ b1) {a2 b2 : P2.obj ⟨op t⟩}
      (ha : HEq a2 a1) (hb : HEq b2 b1), Nonempty (a2 ≅ b2) := by
    intro P1 P2 e t a1 b1 i a2 b2 ha hb; cases e; cases ha; cases hb; exact ⟨i⟩
  have castAppObjHEqSch : ∀ {P1 P2 : SchPseudofunctor.{0}} (e : P1 = P2)
      {G : SchPseudofunctor.{0}} (φ : P1 ⟶ G) (a : LocallyDiscrete Scheme.{0}ᵒᵖ)
      {y1 : P2.obj a} {y2 : P1.obj a} (hy : HEq y1 y2),
      HEq (((Eq.rec (motive := fun P _ => P ⟶ G) φ e).app a).toFunctor.obj y1)
        ((φ.app a).toFunctor.obj y2) := by
    intro P1 P2 e G φ a y1 y2 hy; cases e; cases hy; exact HEq.rfl
  have heqAppObj : ∀ (a : LocallyDiscrete Scheme.{0}ᵒᵖ)
      {y1 : T.C.toSchPseudofunctor.obj a}
      {y2 : (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))).obj a} (hy : HEq y1 y2),
      HEq ((m.c.app a).toFunctor.obj y1) ((c₂.app a).toFunctor.obj y2) := by
    intro a y1 y2 hy
    have hcast : HEq (Eq.rec (motive := fun P _ => P ⟶ MarkedCurveSections.curvePseudofunctor n) m.c hCeq.symm) c₂ :=
      (eqRec_heq (φ := fun P => P ⟶ MarkedCurveSections.curvePseudofunctor n) hCeq.symm m.c).trans hc.symm
    have heqEq : (Eq.rec (motive := fun P _ => P ⟶ MarkedCurveSections.curvePseudofunctor n) m.c hCeq.symm) = c₂ :=
      eq_of_heq hcast
    have h1 : HEq (((Eq.rec (motive := fun P _ => P ⟶ MarkedCurveSections.curvePseudofunctor n) m.c hCeq.symm).app a).toFunctor.obj y2)
        ((m.c.app a).toFunctor.obj y1) :=
      castAppObjHEqSch hCeq.symm m.c a hy.symm
    have h2 : ((Eq.rec (motive := fun P _ => P ⟶ MarkedCurveSections.curvePseudofunctor n) m.c hCeq.symm).app a).toFunctor.obj y2 =
        (c₂.app a).toFunctor.obj y2 := by rw [heqEq]
    exact h1.symm.trans (heq_of_eq h2)
  obtain ⟨iM_T, iU_T, eAbs_T, ⟨iM_T', hiM_T', heqM_T⟩, hiU_T, heAbs_T, ht_T, ha, hC_T, iC_T, hiC_T, ⟨αs, -⟩⟩ :=
    isUniversalStableMapTargetAbsoluteLift_unpack_parts Y n β T.p T.q T.theory.h T.theory.F T.theory.valid.1
  have hFF2 := curveModelLiftedProjectionIso Y n β T.p T.q P iM_T iU_T eAbs_T iM_T' hiM_T' heqM_T hiU_T ha
  have heAbs' : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (eAbs_T.app T).toFunctor.IsEquivalence := by
    exact fun T => heAbs_T T.as.unop
  have heP' : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (P.eU.app T).toFunctor.IsEquivalence := by
    exact fun T => P.eU_isEquivalence T.as.unop
  obtain ⟨l, hlEq, hlrel, hcancel⟩ := lift_equivalence_descent eAbs_T P.eU heAbs' heP'
  obtain ⟨hcell⟩ := hcancel (TauCeti.Stack.twoFiberProduct.fst T.p T.q) P.π hFF2
  refine ⟨l, (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 (fun S => hlEq ⟨op S⟩), ⟨hcell.symm⟩, ?_⟩
  intro S w
  classical
  have : (eAbs_T.app ⟨op S⟩).toFunctor.IsEquivalence := heAbs_T S
  let z := Functor.objPreimage (eAbs_T.app ⟨op S⟩).toFunctor (ULiftHom.objUp.{1, 1} w)
  have ez : (eAbs_T.app ⟨op S⟩).toFunctor.obj z ≅ ULiftHom.objUp.{1, 1} w :=
    Functor.objObjPreimageIso _ _
  obtain ⟨g, x, ⟨hxz⟩⟩ := exists_sliceLift_of_isSliceInclusion hiU_T z
  have hincl : (inclFibre (F := (tautologicalCurve Y n β).1) S g).obj x ≅ z :=
    eqToIso (congrArg (fun F => F.obj x) (hiU_T.choose (Over.mk g)).symm) ≪≫ hxz
  refine ⟨g, x, ?_, ?_, ?_⟩
  · obtain ⟨hθ⟩ := hlrel
    exact ⟨(P.eU.app ⟨op S⟩).toFunctor.mapIso hincl ≪≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hθ ⟨op S⟩)).app z).symm ≪≫
      ((liftStrongTrans.{1} l).app ⟨op S⟩).toFunctor.mapIso ez⟩
  · obtain ⟨hisoIC⟩ : Nonempty (iC_T ≅ iC) := ⟨isoOfIsSliceInclusion hiC_T hiC⟩
    let v := (Cat.Hom.toNatIso (αs ⟨op (Over.mk g)⟩)).app x
    have stepA :=
      ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd T.p T.q)).app ⟨op S⟩).toFunctor.mapIso ez.symm ≪≫
        ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd T.p T.q)).app ⟨op S⟩).toFunctor.mapIso
          ((eAbs_T.app ⟨op S⟩).toFunctor.mapIso hxz.symm) ≪≫ v
    have isoI1 : w.snd ≅ ((Eq.rec (motive := fun P _ => (universalPrestableCurve.{0} n).over (Spec (.of ℂ)) ⟶
          (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp P) iC_T hC_T).app ⟨op (Over.mk g)⟩).toFunctor.obj x.snd :=
      ULiftHom.down.mapIso stepA
    have isoTC : ((Eq.rec (motive := fun P _ => (universalPrestableCurve.{0} n).over (Spec (.of ℂ)) ⟶
            (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp P) iC_T hC_T).app ⟨op (Over.mk g)⟩).toFunctor.obj x.snd ≅
        Eq.rec (motive := fun P _ => P.obj ⟨op S⟩) (((iC).app ⟨op (Over.mk g)⟩).toFunctor.obj x.snd) hCeq :=
      (isoOfHEqObj hC_T ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hisoIC ⟨op (Over.mk g)⟩)).app x.snd)
        (castAppObjHEq hC_T iC_T ⟨op (Over.mk g)⟩ x.snd)
        (eqRec_heq (φ := fun P => P.obj ⟨op S⟩) hCeq (((iC).app ⟨op (Over.mk g)⟩).toFunctor.obj x.snd))).some
    have hmc : (m.c.app ⟨op S⟩).toFunctor.obj
          (Eq.rec (motive := fun P _ => P.obj ⟨op S⟩) (((iC).app ⟨op (Over.mk g)⟩).toFunctor.obj x.snd) hCeq) =
        (c₂.app ⟨op S⟩).toFunctor.obj (((iC).app ⟨op (Over.mk g)⟩).toFunctor.obj x.snd) :=
      eq_of_heq (heqAppObj ⟨op S⟩
        (eqRec_heq (φ := fun P => P.obj ⟨op S⟩) hCeq (((iC).app ⟨op (Over.mk g)⟩).toFunctor.obj x.snd)))
    have hic : (c₂.app ⟨op S⟩).toFunctor.obj (((iC).app ⟨op (Over.mk g)⟩).toFunctor.obj x.snd) ≅
        (show (curvePseudofunctor n).obj ⟨op S⟩ from x.snd) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ic₂ ⟨op (Over.mk g)⟩)).app x.snd
    exact ⟨(m.c.app ⟨op S⟩).toFunctor.mapIso (isoI1 ≪≫ isoTC) ≪≫ eqToIso hmc ≪≫ hic⟩
  · have h1 := onComparison_point_eq_of_iso Y n β T.p T.q iU_T eAbs_T T.theory.F ht_T hiU_T (z := z) (u := w) ez
    refine h1.trans ((sliceExtensionTargetPoint_eq_of_hom Y n β hxz.hom).symm.trans
      ((sliceExtensionTargetPoint_iU Y n β iU_T hiU_T (Over.mk g) x).trans ?_))
    have h4 : ((universalTargetMorphism Y n β).app ⟨op (Over.mk g)⟩).toFunctor.obj x =
        ULift.up (Discrete.mk (yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
          x.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap g)) := rfl
    rw [h4]
    exact universalTargetCodomainPoint_of_ulift Y (T := ⟨op (Over.mk g)⟩) _

end HodgeAtoms.Stack
