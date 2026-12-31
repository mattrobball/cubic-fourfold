module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_geometry_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_raw_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_section_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_transport_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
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

/-- The universal curve in the obstruction theory is the stack of sections of the stable maps’ source curves. The section recovers the value of the target map and agrees with the corresponding marking whenever the pointed prestable curve is marked there. -/
theorem curveModelEvaluationSections
    {iC : (universalPrestableCurve.{0} n).over (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))))}
    {c₂ : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      (universalPrestableCurve.{0} n).data.curve}
    (hiC : IsSliceInclusion.{1,0,0,1} _ iC)
    (ic₂ : iC ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft c₂ ≅ 𝟙 _)
    (hc : HEq c₂ m.c)
    (hCeq : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) = T.C.toSchPseudofunctor) :
    ∃ B : SS(π(T)), ∀ (S : Scheme.{0}) (w : ob(U(T),S)),
    (fib[T.theory.F,⟨op S⟩].obj w).down.as = (B.point at(S,w)).1 ≫ target(Y,n,β,at(S,w.fst)) ∧
    ∀ j : Fin n, pt(m,S,w) = ((om(m,at(S,w.fst))).marking j).hom →
      (B.point at(S,w)).1 = (stableMapCurveMark j at(S,w.fst)).1 := by
  let P := chosenStableMapMarkedCotangentPresentation Y n β T.theory.hM
  obtain ⟨l,hl,o,hw⟩ := curveModelSectionPresentation T m hiC ic₂ hc hCeq P
  obtain ⟨A,-,ha⟩ := exists_presentation_sections P
  obtain ⟨B,hB⟩ := A.transportEquiv l hl o
  refine ⟨B, fun S w => ?_⟩
  obtain ⟨α,hα⟩ := hB S w
  exact curveModelRawPoint T m P A ha B l S w α hα (hw S w)

/-- Given an objectwise identification of the marked source curves with the stable map domains over the base, and a comparison on the slice of the universal prestable curve, there is a natural identification that also respects evaluation at every point. -/
theorem curveModelValueAux
    {iC : (universalPrestableCurve.{0} n).over (Spec (.of ℂ)) ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))))}
    {c₂ : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
      (universalPrestableCurve.{0} n).data.curve}
    (hiC : IsSliceInclusion.{1,0,0,1} _ iC)
    (ic₂ : iC ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft c₂ ≅ 𝟙 _)
    (hc : HEq c₂ m.c)
    (hCeq : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) = T.C.toSchPseudofunctor)
    (total : ∀ z : CoGrothendieck M(Y,n,β).toSchPseudofunctor,
      (om(m,z)).space.left.obj ≅ yoneda.obj ((K).obj z))
    (hb : ∀ z, (total z).hom ≫ yoneda.map (stableMapCurveBase z) = (om(m,z)).space.hom.hom)
    (hm : ∀ z (j : Fin n), ((om(m,z)).marking j).hom ≫ (total z).hom =
      yoneda.map (stableMapCurveMark j z).1) : Nonempty T.CurveModel := by
  let L := CoGrothendieck.map (T.p.vcomp m.b)
  let d {z w : CoGrothendieck M(Y,n,β).toSchPseudofunctor} (f : z ⟶ w) :
      (K).obj z ⟶ (K).obj w :=
    yoneda.preimage ((total z).inv ≫ HodgeAtoms.markedCurveTotalMap (L.map f) ≫ (total w).hom)
  have hd {z w} (f : z ⟶ w) :
      yoneda.map (d f) = (total z).inv ≫ HodgeAtoms.markedCurveTotalMap (L.map f) ≫ (total w).hom :=
    yoneda.map_preimage _
  let D : CoGrothendieck M(Y,n,β).toSchPseudofunctor ⥤ Scheme.{0} :=
    { obj := (K).obj
      map := d
      map_id := by
        intro z
        apply yoneda.map_injective
        erw [hd, L.map_id, HodgeAtoms.markedCurveTotalMap_id, Category.id_comp, Iso.inv_hom_id, yoneda.map_id]
      map_comp := by
        intro z w u f g
        apply yoneda.map_injective
        rw [hd, L.map_comp, HodgeAtoms.markedCurveTotalMap_comp, yoneda.map_comp, hd, hd]
        simp only [Category.assoc, Iso.hom_inv_id_assoc] }
  have hn {z w} (f : z ⟶ w) :
      HodgeAtoms.markedCurveTotalMap (L.map f) ≫ (total w).hom =
        (total z).hom ≫ yoneda.map (D.map f) := by
    rw [show D.map f = d f from rfl, hd, Iso.hom_inv_id_assoc]
  have hp {z w} (f : z ⟶ w) :
      IsPullback (D.map f) (stableMapCurveBase z) (stableMapCurveBase w) f.base := by
    have H : IsPullback (yoneda.map (D.map f)) (yoneda.map (stableMapCurveBase z))
        (yoneda.map (stableMapCurveBase w)) (yoneda.map f.base) :=
      (HodgeAtoms.markedCurveTotalMap_cartesian (L.map f)).1.of_iso
        (total z) (total w) (Iso.refl _) (Iso.refl _) (hn f)
        ((Category.comp_id _).trans (hb z).symm) ((Category.comp_id _).trans (hb w).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm)
    apply IsPullback.of_map yoneda _ H
    apply yoneda.map_injective
    exact (yoneda.map_comp _ _).trans (H.w.trans (yoneda.map_comp _ _).symm)
  have hmark {z w} (f : z ⟶ w) (j : Fin n) :
      (stableMapCurveMark j z).1 ≫ D.map f = f.base ≫ (stableMapCurveMark j w).1 := by
    apply yoneda.map_injective
    refine (yoneda.map_comp _ _).trans (Eq.trans ?_ (yoneda.map_comp _ _).symm)
    erw [← hm z j, ← hm w j, Category.assoc, ← hn,
      ← Category.assoc, (HodgeAtoms.markedCurveTotalMap_cartesian (L.map f)).2 j, Category.assoc]
  obtain ⟨A,hA⟩ := curveModelGeometrySections T m D stableMapCurveBase hp total hb hn
  obtain ⟨B,hB⟩ := curveModelEvaluationSections T m hiC ic₂ hc hCeq
  obtain ⟨e,he,hept⟩ := SectionStack.changeOfCoordinates (Q := M(Y,n,β)) (U := U(T)) (p := π(T)) A B
  refine ⟨{ toCurveStackModel := m
            total := fun z => total z ≪≫ yoneda.mapIso (e.app z)
            total_base := ?_
            total_mark := ?_
            total_map := ?_
            value := ?_ }⟩
  · intro z
    change ((total z).hom ≫ yoneda.map (e.hom.app z)) ≫ _ = _
    rw [Category.assoc, ← yoneda.map_comp, he, hb]
  · rintro ⟨S,x⟩ j
    let z := at(S,x)
    obtain ⟨w,θ,hθ⟩ := A.exists_point S x (stableMapCurveMark j z)
    let f := (CoGrothendieck.ι M(Y,n,β).toSchPseudofunctor S).map θ.hom
    have ma : (stableMapCurveMark j z).1 ≫ D.map f = (A.point at(S,w)).1 := by
      have ht := sectionPresheaf_map_comp D stableMapCurveBase hp f (A.point at(S,w))
      rw [hθ] at ht
      exact ht.trans (Category.id_comp _)
    have hma : (A.point at(S,w)).1 = (stableMapCurveMark j at(S,w.fst)).1 :=
      ma.symm.trans ((hmark f j).trans (Category.id_comp _))
    have hpt : pt(m,S,w) = ((om(m,at(S,w.fst))).marking j).hom := by
      apply (cancel_mono (total at(S,w.fst)).hom).mp
      rw [hA, hm, hma]
    have hfix : (stableMapCurveMark j z).1 ≫ e.hom.app z = (stableMapCurveMark j z).1 := by
      have : IsIso f := by unfold f; infer_instance
      have : IsIso ((K).map f) := (K).map_isIso f
      apply (cancel_mono ((K).map f)).mp
      erw [Category.assoc, ← e.hom.naturality f, ← Category.assoc, ma, stableMapCurveMark_natural j f, Category.id_comp]
      exact (hept at(S,w)).trans ((hB S w).2 j hpt)
    change _ ≫ (total z).hom ≫ yoneda.map (e.hom.app z) = _
    rw [← Category.assoc, hm, ← yoneda.map_comp, hfix]
  · intro z w f
    change _ ≫ (total w).hom ≫ yoneda.map (e.hom.app w) =
      ((total z).hom ≫ yoneda.map (e.hom.app z)) ≫ _
    rw [← Category.assoc, hn, Category.assoc, Category.assoc, ← yoneda.map_comp,
      ← yoneda.map_comp, e.hom.naturality f]
  · intro S w
    change yoneda.map _ = pt(m,S,w) ≫ ((total at(S,w.fst)).hom ≫ yoneda.map (e.hom.app at(S,w.fst))) ≫ _
    rw [← Category.assoc, ← Category.assoc, hA, ← yoneda.map_comp]
    have h : (A.point at(S,w)).1 ≫ e.hom.app at(S,w.fst) = (B.point at(S,w)).1 := hept _
    rw [h, ← yoneda.map_comp, (hB S w).1]
    rfl

end HodgeAtoms.Stack
