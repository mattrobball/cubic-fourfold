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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_base
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.target_map_iso
import HodgeAtoms.Nodes.«def».qrr_flow.grr.section_postcomp.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_ambient
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal_model_transport
import HodgeAtoms.Nodes.«def».qrr_flow.grr.gluing_postcomp
import HodgeAtoms.Nodes.«def».qrr_flow.grr.glued_family_unique
import HodgeAtoms.Nodes.«def».qrr_flow.grr.family_iso_lift
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cut_lift
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.api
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

set_option quotPrecheck false in
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Gluing followed by a change of target agrees with a gluing over the new target whose two branches are the postcomposed branches. -/
theorem qrrGlueOverAmbient {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
  {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}



    {Q : StackOver (Spec (.of ℂ))}
    {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)}
    {g : StackOver.Hom Q M(Y,k,β)}
    {A : SmoothProjectiveComplexVariety} {j : Y.over ⟶ A.over} {d₁ d₂ d : H₂(A)}
    {a : StackOver.Hom M(Y,n₁,β₁) M(A,n₁,d₁)}
    {b : StackOver.Hom M(Y,n₂,β₂) M(A,n₂,d₂)}
    {c : StackOver.Hom M(Y,k,β) M(A,k,d)}
    (ha : QrrFlowGRRPostcomp j a) (hb : QrrFlowGRRPostcomp j b) (hc : QrrFlowGRRPostcomp j c)
    (G : OneNodeCutGluing Y i₁ i₂ e x y g)
    {W : StackOver (Spec (.of ℂ))} {l : StackOver.Hom W M(A,n₁,d₁)}
    {r : StackOver.Hom W M(A,n₂,d₂)} {p : StackOver.Hom W M(A,k,d)}
    (H : OneNodeCutGluing A i₁ i₂ e l r p) (s : StackOver.Hom Q W)
    (L : Cell(Q.X,M(A,n₁,d₁).X;s.left.vcomp l.left,x.left.vcomp a.left))
    (R : Cell(Q.X,M(A,n₂,d₂).X;s.left.vcomp r.left,y.left.vcomp b.left)) :
    Nonempty (Cell(Q.X,M(A,k,d).X;g.left.vcomp c.left,s.left.vcomp p.left)) := by
  obtain ⟨G'⟩ := qrrGluingPostcomp ha hb hc G
  obtain ⟨H'⟩ := cutGluingTransport s
    (x' := show Q.toOver ⟶ M(A,n₁,d₁).toOver from x ≫ a)
    (y' := show Q.toOver ⟶ M(A,n₂,d₂).toOver from y ≫ b)
    (g' := show Q.toOver ⟶ M(A,k,d).toOver from s ≫ p) L R (Iso.refl _) H
  obtain ⟨η,hη⟩ := qrrGluedFamilyUnique G' H'
  exact qrrFamilyIsoLift η hη

/-- For a splitting above the two ambient degrees the cut stack maps to the chosen node locus, with the prescribed glued family with an extra marking and both ambient branch comparisons. -/
theorem qrrCutToNodes [AlgebraicGeometry.IsClosedImmersion j.left]
    (hx : x₁ + x₂ = β) (h : x₁ ≠ 0 ∨ 3 ≤ I.card+1)
    (h₁ : pf(j,x₁) = d₁) (h₂ : pf(j,x₂) = d₂) :
    ∃ (a : StackOver.Hom M(F,I.card+1,x₁) M(A,I.card+1,d₁))
      (b : StackOver.Hom M(F,Iᶜ.card+2,x₂) M(A,Iᶜ.card+2,d₂))
      (s : ForgettingMarkedSection F (I.card+1) x₁ h (Fin.last I.card)),
      QrrFlowGRRPostcomp j a ∧ QrrFlowGRRPostcomp j b ∧
    ∃ z : StackOver.Hom C.stack D.nodes,
      Nonempty (OneNodeCutGluing F (Fin.last (I.card+1)) 0 D.marks
        (show C.stack.toOver ⟶ M(F,I.card+2,x₁).toOver from C.first ≫ s.hom) C.second
        (show C.stack.toOver ⟶ M(F,n+2,β).toOver from z ≫ StackOver.twoFibreProductFst D.post D.node)) ∧
      Nonempty (Cell(C.stack.X,M(A,I.card+1,d₁).X;
        z.left.vcomp ((StackOver.twoFibreProductSnd D.post D.node).left.vcomp D.left.left),
        C.first.left.vcomp a.left)) ∧
      Nonempty (Cell(C.stack.X,M(A,Iᶜ.card+2,d₂).X;
        z.left.vcomp ((StackOver.twoFibreProductSnd D.post D.node).left.vcomp D.right.left),
        C.second.left.vcomp b.left)) := by
  subst d₁ d₂
  obtain ⟨a,ha⟩ := qrrFlowGRRPostcomp_exists F A j (I.card+1) x₁
  obtain ⟨b,hb⟩ := qrrFlowGRRPostcomp_exists F A j (Iᶜ.card+2) x₂
  obtain ⟨c,hc⟩ := qrrFlowGRRPostcomp_exists F A j (I.card+2) x₁
  obtain ⟨s,p,⟨G⟩⟩ := qrrCutWide D C hx h
  obtain ⟨u,⟨l⟩,⟨r⟩,⟨l'⟩,⟨r'⟩⟩ := qrrCutOver D C s ha hb hc
  obtain ⟨cell⟩ := qrrGlueOverAmbient hc hb D.isPost G D.gluing
    (show C.stack.toOver ⟶ D.W.toOver from u ≫ D.toWide) l' r'
  exact ⟨a,b,s,ha,hb,qrrCutLift D C s u l r p G cell⟩

end HodgeAtoms
