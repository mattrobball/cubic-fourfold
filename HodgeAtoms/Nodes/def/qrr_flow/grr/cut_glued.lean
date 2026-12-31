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
import HodgeAtoms.Nodes.«def».qrr_flow.grr.forget_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction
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

/-- Gluing with a new mark inserted by the clutching section recovers the original glued map after stabilization. -/
theorem qrrSectionGlued (Y : SmoothProjectiveComplexVariety)
    {n m k : ℕ} {i : Fin n} {j : Fin m} {e : OneNodeMarks i j ≃ Fin k}
    {p : OneNodeMarks i.succ j ≃ Fin (k+1)}
    (p0 : ∀ h, p (.inl ⟨0,h⟩) = 0)
    (pl : ∀ t : {t // t ≠ i}, ∀ h, p (.inl ⟨t.val.succ,h⟩) = (e (.inl t)).succ)
    (pr : ∀ t : {t // t ≠ j}, p (.inr t) = (e (.inr t)).succ)
    {β γ δ : H₂(Y)} (h : β ≠ 0 ∨ 3 ≤ n) (s : δ ≠ 0 ∨ 3 ≤ k)
    {Q : StackOver B₀} (x : StackOver.Hom Q M(Y,n,β)) (b : StackOver.Hom Q M(Y,m,γ))
    (g : StackOver.Hom Q M(Y,k+1,δ))
    (sec : ForgettingMarkedSection Y n β h i)
    (a : StackOver.Hom Q M(Y,k,δ))
    (H : OneNodeCutGluing Y i j e x b a)
    (G : OneNodeCutGluing Y i.succ j p
      (show Q.toOver ⟶ M(Y,n+1,β).toOver from x ≫ sec.hom) b g) :
    Nonempty (Cell(Q.X,M(Y,k,δ).X;g.left.vcomp
      (actualStabilizationStableRange Y k δ s).2.val.2.1.left,a.left)) := by
  let u := (actualStabilizationStableRange Y n β h).2.val.2.1
  let v := (actualStabilizationStableRange Y k δ s).2.val.2.1
  let w := show Q.toOver ⟶ M(Y,n+1,β).toOver from x ≫ sec.hom
  let l := show Q.toOver ⟶ M(Y,n,β).toOver from w ≫ u
  let r := show Q.toOver ⟶ M(Y,k,δ).toOver from g ≫ v
  obtain ⟨J⟩ := qrrForgetAssembly Y p0 pl pr h s w b g sec
    (fun z => ⟨((Pseudofunctor.CoGrothendieck.map x.left).obj z).fiber, ⟨Iso.refl _⟩⟩) G
  obtain ⟨c⟩ := forgettingSection_retraction_iso Y n β h i sec
  obtain ⟨J'⟩ := cutGluingTransport (Q := Q) (Q' := Q) (x := l) (y := b) (g := r)
    (x' := x) (y' := b) (g' := r) (𝟙 Q.toOver)
    ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) l.left) ≪≫
      Bicategory.associator (B := SchPseudofunctor.{0}) x.left sec.hom.left u.left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) x.left c ≪≫
      Bicategory.rightUnitor (B := SchPseudofunctor.{0}) x.left)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) b.left)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) r.left) J
  obtain ⟨η,hη⟩ := qrrGluedFamilyUnique J' H
  exact qrrFamilyIsoLift η hη

/-- The node lift followed by forgetting the extra marking is the original cut gluing map. -/
theorem qrrCutGlued     (el : ∀ t : Fin I.card,
      e (.inl ⟨t.castSucc, (Fin.castSucc_lt_last t).ne⟩) = (I.orderEmbOfFin rfl t).castSucc)
    (er : ∀ t : Fin (Iᶜ.card+1), e (.inr ⟨t.succ, Fin.succ_ne_zero t⟩) =
      Fin.snoc (α := fun _ => Fin (n+1)) (fun t => (Iᶜ.orderEmbOfFin rfl t).castSucc) (Fin.last n) t)
    {h : x₁ ≠ 0 ∨ 3 ≤ I.card+1}
    (s : ForgettingMarkedSection F (I.card+1) x₁ h (Fin.last I.card))
    (z : StackOver.Hom C.stack D.nodes)
    (G : OneNodeCutGluing F (Fin.last (I.card+1)) 0 D.marks
      (show C.stack.toOver ⟶ M(F,I.card+2,x₁).toOver from C.first ≫ s.hom) C.second
      (show C.stack.toOver ⟶ M(F,n+2,β).toOver from z ≫ StackOver.twoFibreProductFst D.post D.node)) :
    Nonempty (Cell(C.stack.X,M(F,n+1,β).X;z.left.vcomp D.toMaps.left,C.p.left)) := by
  have pl : ∀ t : {t // t ≠ Fin.last I.card}, ∀ h,
      D.marks (.inl ⟨t.val.succ,h⟩) = (e (.inl t)).succ := by
    rintro ⟨t,ht⟩
    induction t using Fin.lastCases with
    | last => exact (ht rfl).elim
    | cast t =>
      intro v
      rw [el]
      exact D.marks_left t v
  have pr : ∀ t : {t : Fin (Iᶜ.card+2) // t ≠ 0},
      D.marks (.inr t) = (e (.inr t)).succ := by
    rintro ⟨t,ht⟩
    induction t using Fin.cases with
    | zero => exact (ht rfl).elim
    | succ t => rw [er]; exact D.marks_right t ht
  let f := StackOver.twoFibreProductFst D.post D.node
  obtain ⟨a⟩ := qrrSectionGlued F (i := Fin.last I.card) (e := e) (p := D.marks)
    D.marks_extra pl pr h stable C.first C.second
    (show C.stack.toOver ⟶ M(F,n+2,β).toOver from z ≫ f) s C.p C.glue G
  exact ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) z.left f.left
    (actualStabilizationStableRange F (n+1) β stable).2.val.2.1.left).symm ≪≫ a⟩

end HodgeAtoms
