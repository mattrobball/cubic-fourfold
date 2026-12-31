module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_section
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_wide
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_value
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public section

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

variable {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n+1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    {x₁ x₂ : H₂(F)} {e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+1)}
    (C : OneNodeCut F x₁ x₂ β (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) e)

/-- Postcomposing both pieces of the cut lifts to the ambient stack of matched pairs. -/
theorem qrrCutAmbient 
    {a : StackOver.Hom M(F,I.card+1,x₁) M(A,I.card+1,d₁)}
    {b : StackOver.Hom M(F,Iᶜ.card+2,x₂) M(A,Iᶜ.card+2,d₂)}
    (ha : QrrFlowGRRPostcomp j a) (hb : QrrFlowGRRPostcomp j b) :
    ∃ u : StackOver.Hom C.stack D.U,
      Nonempty ((u.left ≫ D.left.left : C.stack.X.toSchPseudofunctor ⟶
        M(A,I.card+1,d₁).X.toSchPseudofunctor) ≅ C.first.left ≫ a.left) ∧
      Nonempty ((u.left ≫ D.right.left : C.stack.X.toSchPseudofunctor ⟶
        M(A,Iᶜ.card+2,d₂).X.toSchPseudofunctor) ≅ C.second.left ≫ b.left) := by
  let X : StackOver.Hom C.stack M(A,I.card+1,d₁) :=
    show C.stack.toOver ⟶ M(A,I.card+1,d₁).toOver from C.first ≫ a
  let Y : StackOver.Hom C.stack M(A,Iᶜ.card+2,d₂) :=
    show C.stack.toOver ⟶ M(A,Iᶜ.card+2,d₂).toOver from C.second ≫ b
  have E : (X.left ≫ ev(A,I.card+1,d₁,Fin.last I.card) :
      C.stack.X.toSchPseudofunctor ⟶ (schemeStack A.scheme).toSchPseudofunctor) =
      Y.left ≫ ev(A,Iᶜ.card+2,d₂,0) := by
    apply strongTrans_eq_of_pt
    intro T q
    have H := qrrCutMatched C.glue T q
    refine (qrrFlowGRRPostcomp_evaluation ha (Fin.last I.card) T
      ((C.first.left.app ⟨op T⟩).toFunctor.obj q)).symm.trans
      (Eq.trans ?_ (qrrFlowGRRPostcomp_evaluation hb 0 T
        ((C.second.left.app ⟨op T⟩).toFunctor.obj q)))
    exact congrArg (· ≫ j.left)
      ((pt_schemeStackMap_apply _ _).trans (H.trans (pt_schemeStackMap_apply _ _).symm))
  obtain ⟨u,⟨l⟩,h⟩ := isTwoCartesian_lift_over_stack (V := C.stack.X) D.matched X.left Y.left (eqToIso E)
  have hu : u.vcomp D.U.toBase = C.stack.toBase := by
    have hw : D.left.left.vcomp M(A,I.card+1,d₁).toBase = D.U.toBase := Over.w D.left
    have hx : X.left.vcomp M(A,I.card+1,d₁).toBase = C.stack.toBase := Over.w X
    rw [← hw, ← hx]
    exact hom_schemeStack_eq_of_iso ((Bicategory.associator (B := SchPseudofunctor.{0})
      u D.left.left M(A,I.card+1,d₁).toBase).symm ≪≫ Bicategory.whiskerRightIso l _)
  exact ⟨Over.homMk u hu, ⟨l⟩, h⟩

/-- For matched maps over a closed immersion, equality after the immersion determines the value on the source. -/
theorem qrrValueOfRight 
    {X N U L R Y : SchPseudofunctor.{0}} {T V : Scheme.{0}}
    (i : T ⟶ V) [AlgebraicGeometry.IsClosedImmersion i]
    (p : X ⟶ N) (s : N ⟶ U) (l : U ⟶ L) (r : U ⟶ R) (y : X ⟶ Y) (b : Y ⟶ R)
    (w : N ⟶ (schemeStack T).toSchPseudofunctor) (v : Y ⟶ (schemeStack T).toSchPseudofunctor)
    (f : L ⟶ (schemeStack V).toSchPseudofunctor) (g : R ⟶ (schemeStack V).toSchPseudofunctor)
    (ha : Nonempty (w ≫ schemeStackMap i ≅ s ≫ l ≫ f))
    (hc : Nonempty (l ≫ f ≅ r ≫ g)) (hr : Nonempty (p ≫ s ≫ r ≅ y ≫ b))
    (hb : b ≫ g = v ≫ schemeStackMap i) : Nonempty (p ≫ w ≅ y ≫ v) := by
  obtain ⟨a⟩ := ha
  obtain ⟨c⟩ := hc
  obtain ⟨d⟩ := hr
  refine qrrFlowGRRValue_cancel i _ _ ⟨?_⟩
  exact (α_ p w _) ≪≫ Bicategory.whiskerLeftIso p
    (a ≪≫ Bicategory.whiskerLeftIso s c ≪≫ (α_ s r g).symm) ≪≫
    (α_ p (s ≫ r) g).symm ≪≫ Bicategory.whiskerRightIso d g ≪≫
    (α_ y b g) ≪≫ Bicategory.whiskerLeftIso y (eqToIso hb) ≪≫
    (α_ y v _).symm

/-- The value at the node agrees with the right attaching evaluation whenever the right branch is carried to the given ambient branch. -/
theorem qrrCutValue 
    [AlgebraicGeometry.IsClosedImmersion j.left]
    {b : StackOver.Hom M(F,Iᶜ.card+2,x₂) M(A,Iᶜ.card+2,d₂)}
    (hb : QrrFlowGRRPostcomp j b) (p : StackOver.Hom C.stack D.nodes)
    (h : Nonempty ((p.left ≫ (StackOver.twoFibreProductSnd D.post D.node).left ≫ D.right.left :
      C.stack.X.toSchPseudofunctor ⟶ M(A,Iᶜ.card+2,d₂).X.toSchPseudofunctor) ≅ C.second.left ≫ b.left)) :
    Nonempty ((p.left ≫ D.nodeValue :
      C.stack.X.toSchPseudofunctor ⟶ (schemeStack F.scheme).toSchPseudofunctor) ≅
      C.second.left ≫ ev(F,Iᶜ.card+2,x₂,0)) := by
  exact qrrValueOfRight j.left p.left (StackOver.twoFibreProductSnd D.post D.node).left
    D.left.left D.right.left C.second.left b.left D.nodeValue ev(F,Iᶜ.card+2,x₂,0)
    ev(A,I.card+1,d₁,Fin.last I.card) ev(A,Iᶜ.card+2,d₂,0)
    D.nodeValue_eq D.matched.twoCell h (qrrFlowGRRPostcomp_value hb 0)

end HodgeAtoms
