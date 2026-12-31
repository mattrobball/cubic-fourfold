module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_section
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.evaluation_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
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

set_option quotPrecheck false in
local notation "val(" f "," Y "," n "," β "," i "," T "," q ")" =>
  pt (yoneda.obj (schemePower (SmoothProjectiveComplexVariety.over Y) n).left)
    (((evaluationProductMorphism Y n β).left.app ⟨op T⟩).toFunctor.obj
      (((Over.Hom.left f).app ⟨op T⟩).toFunctor.obj q)) ≫
    WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i
/-- The families of marked maps pulled back along a map to a stable-map stack. -/
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β


/-- The two attaching sections of a glued family have equal evaluation. -/
theorem qrrCutMatched {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁}
  {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {Q : StackOver (Spec (.of ℂ))}
  {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)}
  {g : StackOver.Hom Q M(Y,k,β)}
    (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    (T : Scheme.{0}) (q : Q.X.toSchPseudofunctor.obj ⟨op T⟩) :
    val(x,Y,n₁,β₁,i₁,T,q) = val(y,Y,n₂,β₂,i₂,T,q) := by
  let z : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨T,q⟩
  let r := G.glue z
  let u := (g.left.app ⟨op T⟩).toFunctor.obj q
  let v := (x.left.app ⟨op T⟩).toFunctor.obj q
  let w := (y.left.app ⟨op T⟩).toFunctor.obj q
  obtain ⟨h, hb⟩ := G.baseLeft z
  obtain ⟨hk, hc⟩ := G.baseRight z
  have l : eqToHom u.2.symm ≫ r.baseLeft.inv.left = eqToHom v.2.symm := by
    rw [← show eqToHom v.2.symm ≫ r.baseLeft.hom.left = eqToHom u.2.symm by
      rw [show r.baseLeft.hom.left = _ from hb, eqToHom_trans], Category.assoc,
      ← Over.comp_left, Iso.hom_inv_id, Over.id_left]
    exact Category.comp_id _
  have b : eqToHom u.2.symm ≫ r.baseRight.inv.left = eqToHom w.2.symm := by
    rw [← show eqToHom w.2.symm ≫ r.baseRight.hom.left = eqToHom u.2.symm by
      rw [show r.baseRight.hom.left = _ from hc, eqToHom_trans], Category.assoc,
      ← Over.comp_left, Iso.hom_inv_id, Over.id_left]
    exact Category.comp_id _
  refine (stableMapEvaluation_coordinate Y n₁ β₁ T v _).trans
    (Eq.trans ?_ (stableMapEvaluation_coordinate Y n₂ β₂ T w _).symm)
  let A := (fam(x,Y,n₁,β₁).obj z).fiber.of.obj
  let B := (fam(y,Y,n₂,β₂).obj z).fiber.of.obj
  let C := (fam(g,Y,k,β).obj z).fiber.of.obj
  change eqToHom v.2.symm ≫ A.curve.marking i₁ ≫ A.map ≫ pullback.fst Y.structureMap v.1.base.hom =
    eqToHom w.2.symm ≫ B.curve.marking i₂ ≫ B.map ≫ pullback.fst Y.structureMap w.1.base.hom
  have H := congrArg (fun a => eqToHom u.2.symm ≫ a ≫ C.map ≫ pullback.fst Y.structureMap u.1.base.hom)
    r.isPushout.w
  have L : r.left ≫ C.map ≫ pullback.fst Y.structureMap u.1.base.hom =
      A.map ≫ pullback.fst Y.structureMap v.1.base.hom := r.left_map
  have R : r.right ≫ C.map ≫ pullback.fst Y.structureMap u.1.base.hom =
      B.map ≫ pullback.fst Y.structureMap w.1.base.hom := r.right_map
  simp only [Category.assoc, L, R] at H
  rw [← l, ← b, Category.assoc, Category.assoc]
  exact H

variable {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n+1} {I : Finset (Fin n)} {d₁ d₂ : H₂(A)}
    (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    {x₁ x₂ : H₂(F)} {e : OneNodeMarks (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) ≃ Fin (n+1)}
    (C : OneNodeCut F x₁ x₂ β (Fin.last I.card) (0 : Fin (Iᶜ.card+2)) e)

/-- Inserting the extra marking at the attaching point on the left branch gives a glued family over the cut stack. -/
theorem qrrCutWide (hx : x₁ + x₂ = β) (h : x₁ ≠ 0 ∨ 3 ≤ I.card+1) :
    ∃ (sec : ForgettingMarkedSection F (I.card+1) x₁ h (Fin.last I.card))
      (p : StackOver.Hom C.stack M(F,n+2,β)),
      Nonempty (OneNodeCutGluing F (Fin.last (I.card+1)) 0 D.marks
        (show C.stack.toOver ⟶ M(F,I.card+2,x₁).toOver from C.first ≫ sec.hom) C.second p) := by
  obtain ⟨s,σ,hs,hσ⟩ := forgettingMarkedSection_exists F _ x₁ h (Fin.last I.card)
  let S : ForgettingMarkedSection F (I.card+1) x₁ h (Fin.last I.card) := ⟨σ,s,hs,hσ⟩
  have hB := baseStackL_dm ℂ
  have pr := properDMStack_hom_isProper C.target_dm hB (stableMapDMRealization_properties.{0} F (n+1) β).2.2.2.2.2
    (toBaseHomL M(F,n+1,β))
  have prop : dmFiniteTypeProperStacks.IsProperStack C.stack := by
    apply isProperStack_of_isProperMorphismDMStacks_toBase C.stack_dm hB
      (dmStackProperComposition C.stack_dm C.target_dm hB C.p _ C.proper pr)
    rw [CategoryTheory.Over.comp_left, toBaseHomL_left]
    exact Over.w C.p
  let X : StackOver.Hom C.stack M(F,I.card+2,x₁) :=
    show C.stack.toOver ⟶ M(F,I.card+2,x₁).toOver from C.first ≫ S.hom
  have H := qrrFlowGRRSectionValues F _ x₁ h _ S (Fin.last (I.card+1)) (.inr rfl)
  suffices H' : ∀ T : Scheme.{0}, ∀ q : C.stack.X.toSchPseudofunctor.obj ⟨op T⟩,
      val(X,F,I.card+2,x₁,Fin.last (I.card+1),T,q) = val(C.second,F,Iᶜ.card+2,x₂,0,T,q) by
    obtain ⟨p,_,G⟩ := oneNode_cutMap F x₁ x₂ β hx _ _ D.marks C.stack_dm prop
      (stableMapDMRealization_dm F (n+2) β) X C.second H'
    exact ⟨S,p,G⟩
  intro T q
  refine Eq.trans ?_ (qrrCutMatched C.glue T q)
  rw [← pt_schemeStackMap_apply, ← pt_schemeStackMap_apply]
  exact congrArg (fun f : M(F,I.card+1,x₁).X.toSchPseudofunctor ⟶
    (schemeStack F.over.left).toSchPseudofunctor =>
    pt (yoneda.obj F.over.left) ((f.app ⟨op T⟩).toFunctor.obj
      ((C.first.left.app ⟨op T⟩).toFunctor.obj q))) H

end HodgeAtoms
