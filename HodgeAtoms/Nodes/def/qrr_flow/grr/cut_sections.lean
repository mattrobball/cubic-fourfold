module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.structure_square
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_curves
import HodgeAtoms.Nodes.«def».qrr_flow.grr.curve_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.evaluation_coordinate

/-! # The universal curve over a cut and its two pieces -/

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
/-- The map to the target of the stable map at the object `z`. -/
local notation "target(" Y "," n "," β "," z ")" =>
  (Pseudofunctor.CoGrothendieck.fiber ((stableMapFamily Y n β).obj z)).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap Y)
      ((stableMapFamily Y n β).obj z).base.hom
set_option quotPrecheck false in
/-- The universal curve pulled back along `f`, its projection and its map to the universal curve. -/
local notation "crv(" f "," U ")" =>
  twoFibreProductStack (Over.Hom.left f) (StableMapUniversalCurve.proj U)
set_option quotPrecheck false in
local notation "prj(" f "," U ")" =>
  (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (Over.Hom.left f) (StableMapUniversalCurve.proj U))
set_option quotPrecheck false in
local notation "val(" f "," U ")" =>
  (Pseudofunctor.StrongTrans.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left f)
    (StableMapUniversalCurve.proj U)) (StableMapUniversalCurve.f U))

/-- Two maps from a stack to a presheaf with the same values are equal. -/
private theorem ext_of_points {F : SchPseudofunctor.{0}} {P : Scheme.{0}ᵒᵖ ⥤ Type}
    (e e' : F ⟶ Pseudofunctor.ofPresheaf P)
    (h : ∀ w : CoGrothendieck F, pt P ((e.app ⟨op w.base⟩).toFunctor.obj w.fiber) =
      pt P ((e'.app ⟨op w.base⟩).toFunctor.obj w.fiber)) : e = e' :=
  strongTrans_ofPresheaf_ext _ _ (fun a q => h (CoGrothendieck.mk a.as.unop q))

section Values
variable {Q C C' F : SchPseudofunctor.{0}} {π : C ⟶ Q} {π' : C' ⟶ Q}
  {K K' : CoGrothendieck Q ⥤ Scheme.{0}} {b : ∀ z, K.obj z ⟶ z.base}
  {h : ∀ {z w : CoGrothendieck Q} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base}
  {b' : ∀ z, K'.obj z ⟶ z.base}
  {h' : ∀ {z w : CoGrothendieck Q} (f : z ⟶ w), IsPullback (K'.map f) (b' z) (b' w) f.base}
  {S : Scheme.{0}}

/-- The value of a map to a stack of sections, computed after a change of the object of the base. -/
private theorem value_of_points (A : SectionStack K b h π) (τ : ∀ z, K.obj z ⟶ S)
    (hτ : ∀ {z w : CoGrothendieck Q} (f : z ⟶ w), K.map f ≫ τ w = τ z)
    (u : C ⟶ Pseudofunctor.ofPresheaf (yoneda.obj S))
    (vu : ∀ w : CoGrothendieck C, pt (yoneda.obj S) ((u.app ⟨op w.base⟩).toFunctor.obj w.fiber) =
      (A.point w).1 ≫ τ ((CoGrothendieck.map π).obj w))
    (f : F ⟶ C) {ρ : F ⟶ Q} (ε : f ≫ π ≅ ρ) (w : CoGrothendieck F) :
    pt (yoneda.obj S) (((f ≫ u).app ⟨op w.base⟩).toFunctor.obj w.fiber) =
      ((A.point ((CoGrothendieck.map f).obj w)).1 ≫ K.map ((coGrothendieckMapIso ε).hom.app w)) ≫
        τ ((CoGrothendieck.map ρ).obj w) := by
  refine (vu ((CoGrothendieck.map f).obj w)).trans (Eq.symm ?_)
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hτ _))

/-- A map of stacks of sections given on points by a map of families over `S` is a map over `S`. -/
private theorem value_of_piece (A : SectionStack K b h π) (τ : ∀ z, K.obj z ⟶ S)
    (hτ : ∀ {z w : CoGrothendieck Q} (f : z ⟶ w), K.map f ≫ τ w = τ z)
    (u : C ⟶ Pseudofunctor.ofPresheaf (yoneda.obj S))
    (vu : ∀ w : CoGrothendieck C, pt (yoneda.obj S) ((u.app ⟨op w.base⟩).toFunctor.obj w.fiber) =
      (A.point w).1 ≫ τ ((CoGrothendieck.map π).obj w))
    (A' : SectionStack K' b' h' π') (τ' : ∀ z, K'.obj z ⟶ S)
    (u' : C' ⟶ Pseudofunctor.ofPresheaf (yoneda.obj S))
    (vu' : ∀ w : CoGrothendieck C', pt (yoneda.obj S) ((u'.app ⟨op w.base⟩).toFunctor.obj w.fiber) =
      (A'.point w).1 ≫ τ' ((CoGrothendieck.map π').obj w))
    (L : K' ⟶ K) (tL : ∀ z, L.app z ≫ τ z = τ' z) (l : C' ⟶ C) (ε : l ≫ π ≅ π')
    (p : ∀ w, (A.point ((CoGrothendieck.map l).obj w)).1 ≫ K.map ((coGrothendieckMapIso ε).hom.app w) =
      (A'.point w).1 ≫ L.app _) : u' = l ≫ u := by
  refine ext_of_points _ _ (fun w => (vu' w).trans (Eq.trans ?_ (value_of_points A τ hτ u vu l ε w).symm))
  refine Eq.trans ?_ (congrArg (· ≫ τ _) (p w)).symm
  exact (congrArg (_ ≫ ·) (tL _)).symm.trans (Category.assoc _ _ _).symm

end Values

/-- **A stack of sections over a target glued from two pieces.** -/
private theorem exists_glued_values {Q U L R : StackInGroupoids.{0}}
    {π : U.toSchPseudofunctor ⟶ Q.toSchPseudofunctor} {πL : L.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {πR : R.toSchPseudofunctor ⟶ Q.toSchPseudofunctor}
    {K KL KR : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{0}} {b : ∀ z, K.obj z ⟶ z.base}
    {h : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w),
      IsPullback (K.map f) (b z) (b w) f.base}
    {bL : ∀ z, KL.obj z ⟶ z.base}
    {hL : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w),
      IsPullback (KL.map f) (bL z) (bL w) f.base}
    {bR : ∀ z, KR.obj z ⟶ z.base}
    {hR : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w),
      IsPullback (KR.map f) (bR z) (bR w) f.base}
    (hQ : IsDeligneMumford Q) (hU : IsDeligneMumford U)
    (hL' : IsDeligneMumford L) (hR' : IsDeligneMumford R) (A : SectionStack K b h π)
    (BL : SectionStack KL bL hL πL) (BR : SectionStack KR bR hR πR) (φL : KL ⟶ K) (φR : KR ⟶ K)
    (oL : ∀ z, φL.app z ≫ b z = bL z) (oR : ∀ z, φR.app z ≫ b z = bR z)
    (mL : CoGrothendieck.forget Q.toSchPseudofunctor ⟶ KL)
    (mR : CoGrothendieck.forget Q.toSchPseudofunctor ⟶ KR) (sL : ∀ z, mL.app z ≫ bL z = 𝟙 _)
    (cL : ∀ z, IsClosedImmersion (φL.app z)) (cR : ∀ z, IsClosedImmersion (φR.app z))
    (dL : ∀ z, IsClosedImmersion (mL.app z)) (dR : ∀ z, IsClosedImmersion (mR.app z))
    (po : ∀ z, IsPushout (mL.app z) (mR.app z) (φL.app z) (φR.app z)) {S : Scheme.{0}}
    (τ : ∀ z, K.obj z ⟶ S)
    (hτ : ∀ {z w : CoGrothendieck Q.toSchPseudofunctor} (f : z ⟶ w), K.map f ≫ τ w = τ z)
    (u : U.toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf (yoneda.obj S))
    (vu : ∀ w : CoGrothendieck U.toSchPseudofunctor,
      pt (yoneda.obj S) ((u.app ⟨op w.base⟩).toFunctor.obj w.fiber) =
        (A.point w).1 ≫ τ ((CoGrothendieck.map π).obj w))
    (τL : ∀ z, KL.obj z ⟶ S) (uL : L.toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf (yoneda.obj S))
    (vL : ∀ w : CoGrothendieck L.toSchPseudofunctor,
      pt (yoneda.obj S) ((uL.app ⟨op w.base⟩).toFunctor.obj w.fiber) =
        (BL.point w).1 ≫ τL ((CoGrothendieck.map πL).obj w))
    (tL : ∀ z, φL.app z ≫ τ z = τL z)
    (τR : ∀ z, KR.obj z ⟶ S) (uR : R.toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf (yoneda.obj S))
    (vR : ∀ w : CoGrothendieck R.toSchPseudofunctor,
      pt (yoneda.obj S) ((uR.app ⟨op w.base⟩).toFunctor.obj w.fiber) =
        (BR.point w).1 ≫ τR ((CoGrothendieck.map πR).obj w))
    (tR : ∀ z, φR.app z ≫ τ z = τR z)
    (e : Q.toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf (yoneda.obj S))
    (ve : ∀ w : CoGrothendieck Q.toSchPseudofunctor,
      pt (yoneda.obj S) ((e.app ⟨op w.base⟩).toFunctor.obj w.fiber) = mR.app w ≫ τR w) :
    ∃ (l : L.toSchPseudofunctor ⟶ U.toSchPseudofunctor) (r : R.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
      (s : Q.toSchPseudofunctor ⟶ U.toSchPseudofunctor),
      Nonempty (l ≫ π ≅ πL) ∧ Nonempty (r ≫ π ≅ πR) ∧ Nonempty (s ≫ π ≅ 𝟙 Q.toSchPseudofunctor) ∧
      uL = l ≫ u ∧ uR = r ≫ u ∧ e = s ≫ u ∧ FunctionsGlue hU hL' hR' hQ l r s := by
  obtain ⟨l, r, s, εL, εR, ε, pL, pR, pS, glue⟩ := exists_glued_sections hQ hU hL' hR' A BL BR φL φR oL oR
    mL mR sL cL cR dL dR po
  refine ⟨l, r, s, ⟨εL⟩, ⟨εR⟩, ⟨ε⟩, value_of_piece A τ hτ u vu BL τL uL vL φL tL l εL pL,
    value_of_piece A τ hτ u vu BR τR uR vR φR tR r εR pR, ?_, glue⟩
  refine ext_of_points _ _ (fun w => (ve w).trans (Eq.trans ?_ (value_of_points A τ hτ u vu s ε w).symm))
  refine Eq.trans ?_ (congrArg (· ≫ τ _) (pS w)).symm
  exact (congrArg (_ ≫ ·) (tR w)).symm.trans (Category.assoc _ _ _).symm

/-- The maps of curves of stable maps keep the maps to the target. -/
private theorem curve_map_target {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {z w : CoGrothendieck M(Y,n,β).X.toSchPseudofunctor} (f : z ⟶ w) :
    (stableMapCurve Y n β).map f ≫ target(Y,n,β,w) = target(Y,n,β,z) :=
  (markedMapCurveMap_cartesian ((stableMapFamily Y n β).map f)).2.2

/-- The value of a mark of a family of stable maps. -/
private theorem mark_value {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {Q : StackOver (Spec (.of ℂ))} (y : StackOver.Hom Q M(Y,n,β)) (j : Fin n)
    (w : CoGrothendieck Q.X.toSchPseudofunctor) :
    pt (yoneda.obj Y.scheme) (((y.left.vcomp ((evaluationProductMorphism Y n β).left.vcomp
        (schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) j)))).app
          ⟨op w.base⟩).toFunctor.obj w.fiber) =
      (stableMapCurveMark j ((CoGrothendieck.map y.left).obj w)).1 ≫
        target(Y,n,β,((CoGrothendieck.map y.left).obj w)) := by
  refine (stableMapEvaluation_coordinate Y n β w.base ((y.left.app ⟨op w.base⟩).toFunctor.obj w.fiber)
    j).trans ?_
  exact (Category.assoc _ _ _).symm

/-- **The universal curve over a cut, its two pieces and its node.** Let the stable maps that `g` attaches to
the objects of `Q` be glued at one node from those of `x` and `y`. Then the pulled-back universal curves of
`x` and `y` map to that of `g`, over `Q` and over the target, the node is a section of it with value the value of
the mark `j`, and the functions on it are the pairs of functions on the two pieces that agree at the
node. -/
theorem qrrFlowGRRCutSections {Y : SmoothProjectiveComplexVariety} {nG nL nR : ℕ} {βG βL βR : H₂(Y)}
    {Q : StackOver (Spec (.of ℂ))} (hQ : IsDeligneMumford Q.X) {x : StackOver.Hom Q M(Y,nL,βL)}
    {y : StackOver.Hom Q M(Y,nR,βR)} {g : StackOver.Hom Q M(Y,nG,βG)} {i : Fin nL} {j : Fin nR}
    {e : OneNodeMarks i j ≃ Fin nG} (cut : OneNodeCutGluing Y i j e x y g)
    (UG : StableMapUniversalCurve Y nG βG) (UL : StableMapUniversalCurve Y nL βL)
    (UR : StableMapUniversalCurve Y nR βR) (hC : IsDeligneMumford crv(g,UG))
    (hL : IsDeligneMumford crv(x,UL)) (hR : IsDeligneMumford crv(y,UR)) :
    ∃ (l : crv(x,UL).toSchPseudofunctor ⟶ crv(g,UG).toSchPseudofunctor)
      (r : crv(y,UR).toSchPseudofunctor ⟶ crv(g,UG).toSchPseudofunctor)
      (s : Q.X.toSchPseudofunctor ⟶ crv(g,UG).toSchPseudofunctor),
      Nonempty (l ≫ prj(g,UG) ≅ prj(x,UL)) ∧ Nonempty (r ≫ prj(g,UG) ≅ prj(y,UR)) ∧
      Nonempty (s ≫ prj(g,UG) ≅ 𝟙 Q.X.toSchPseudofunctor) ∧
      val(x,UL) = l ≫ val(g,UG) ∧ val(y,UR) = r ≫ val(g,UG) ∧
      y.left.vcomp ((evaluationProductMorphism Y nR βR).left.vcomp
        (schemeStackMap (WidePullback.π (fun _ : Fin nR => Y.over.hom) j))) = s ≫ val(g,UG) ∧
      FunctionsGlue hC hL hR hQ l r s := by
  obtain ⟨L, R, ⟨oL, oR⟩, ⟨cL, cR⟩, po, tL, tR⟩ := qrrFlowGRRCutCurves cut
  obtain ⟨mL, eL, dL⟩ := qrrFlowGRRCutMark x i
  obtain ⟨mR, eR, dR⟩ := qrrFlowGRRCutMark y j
  obtain ⟨A, vA⟩ := qrrFlowGRRCurvePoints g UG
  obtain ⟨AL, vL⟩ := qrrFlowGRRCurvePoints x UL
  obtain ⟨AR, vR⟩ := qrrFlowGRRCurvePoints y UR
  exact exists_glued_values hQ hC hL hR A AL AR L R oL oR mL mR
    (fun z => (congrArg (· ≫ stableMapCurveBase _) (eL z)).trans (stableMapCurveMark i _).2)
    cL cR dL dR (fun z => by rw [eL, eR]; exact po z)
    (fun z => target(Y,nG,βG,((CoGrothendieck.map g.left).obj z))) (fun f => curve_map_target _) _ vA
    (fun z => target(Y,nL,βL,((CoGrothendieck.map x.left).obj z))) _ vL tL
    (fun z => target(Y,nR,βR,((CoGrothendieck.map y.left).obj z))) _ vR tR _
    (fun w => (mark_value y j w).trans (congrArg (· ≫ target(Y,nR,βR,((CoGrothendieck.map y.left).obj w)))
      (eR w).symm))

end HodgeAtoms
