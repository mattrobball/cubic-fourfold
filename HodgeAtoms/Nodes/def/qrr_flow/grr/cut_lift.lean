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

/-- Every map from a stable-map cut to the stack of nodes is proper. -/
theorem qrrCutProper (p : StackOver.Hom C.stack D.nodes) :
    IsProperMorphismDMStacks C.stack_dm D.nodes_dm p := by
  have hB := baseStackL_dm ℂ
  have pr := properDMStack_hom_isProper C.target_dm hB (stableMapDMRealization_properties.{0} F (n+1) β).2.2.2.2.2
    (toBaseHomL M(F,n+1,β))
  have prop : dmFiniteTypeProperStacks.IsProperStack C.stack := by
    apply isProperStack_of_isProperMorphismDMStacks_toBase C.stack_dm hB
      (dmStackProperComposition C.stack_dm C.target_dm hB C.p _ C.proper pr)
    rw [CategoryTheory.Over.comp_left, toBaseHomL_left]
    exact Over.w C.p
  exact properDMStack_hom_isProper C.stack_dm D.nodes_dm prop p

/-- An identification of the left branch before insertion and the comparison of sections identify the left branch after insertion. -/
theorem qrrWideProjection 
    {Q U W L R X P : SchPseudofunctor.{0}} (u : Q ⟶ U) (t : U ⟶ W)
    (l : U ⟶ L) (w : W ⟶ R) (s : L ⟶ R)
    (x : Q ⟶ X) (a : X ⟶ L) (b : P ⟶ R) (h : X ⟶ P)
    (ht : Nonempty (t ≫ w ≅ l ≫ s)) (hl : Nonempty (u ≫ l ≅ x ≫ a))
    (hs : Nonempty (h ≫ b ≅ a ≫ s)) : Nonempty ((u ≫ t) ≫ w ≅ (x ≫ h) ≫ b) := by
  obtain ⟨e⟩ := ht
  obtain ⟨c⟩ := hl
  obtain ⟨k⟩ := hs
  exact ⟨(α_ u t w) ≪≫ Bicategory.whiskerLeftIso u e ≪≫ (α_ u l s).symm ≪≫
    Bicategory.whiskerRightIso c s ≪≫ (α_ x a s) ≪≫ Bicategory.whiskerLeftIso x k.symm ≪≫
    (α_ x h b).symm⟩

/-- The lift to matched pairs commutes with insertion of the extra marking on the left and preserves the right piece. -/
theorem qrrCutOver 
    [AlgebraicGeometry.IsClosedImmersion j.left]
    {h : x₁ ≠ 0 ∨ 3 ≤ I.card+1} (s : ForgettingMarkedSection F (I.card+1) x₁ h (Fin.last I.card))
    {a : StackOver.Hom M(F,I.card+1,x₁) M(A,I.card+1,d₁)}
    {b : StackOver.Hom M(F,Iᶜ.card+2,x₂) M(A,Iᶜ.card+2,d₂)}
    {c : StackOver.Hom M(F,I.card+2,x₁) M(A,I.card+2,d₁)}
    (ha : QrrFlowGRRPostcomp j a) (hb : QrrFlowGRRPostcomp j b) (hc : QrrFlowGRRPostcomp j c) :
    ∃ u : StackOver.Hom C.stack D.U,
      Nonempty (Cell(C.stack.X,M(A,I.card+1,d₁).X;u.left.vcomp D.left.left,C.first.left.vcomp a.left)) ∧
      Nonempty (Cell(C.stack.X,M(A,Iᶜ.card+2,d₂).X;u.left.vcomp D.right.left,C.second.left.vcomp b.left)) ∧
      Nonempty (Cell(C.stack.X,M(A,I.card+2,d₁).X;
        (u.left.vcomp D.toWide.left).vcomp D.wideLeft.left,(C.first.left.vcomp s.hom.left).vcomp c.left)) ∧
      Nonempty (Cell(C.stack.X,M(A,Iᶜ.card+2,d₂).X;
        (u.left.vcomp D.toWide.left).vcomp D.wideRight.left,C.second.left.vcomp b.left)) := by
  obtain ⟨u,l,⟨r⟩⟩ := qrrCutAmbient D C ha hb
  obtain ⟨k⟩ := D.toWide_right
  exact ⟨u,l,⟨r⟩,qrrWideProjection u.left D.toWide.left D.left.left D.wideLeft.left D.sec.hom.left
    C.first.left a.left c.left s.hom.left D.toWide_left l (qrrSectionPostcomp s D.sec ha hc),
    ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) u.left D.toWide.left D.wideRight.left) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left k ≪≫ r⟩⟩

/-- A compatible pair lifts to the fibre product with the prescribed comparisons on maps from the second factor. -/
theorem qrrPairLift 
    {Q M U W N L R : StackOver B₀} (a : StackOver.Hom M N) (b : StackOver.Hom U N)
    (t : StackOver.Hom U W) (d : StackOver.Hom W N) (x : StackOver.Hom U L) (y : StackOver.Hom U R)
    (p : StackOver.Hom Q M) (u : StackOver.Hom Q U)
    (X : Q.X.toSchPseudofunctor ⟶ L.X.toSchPseudofunctor)
    (Y : Q.X.toSchPseudofunctor ⟶ R.X.toSchPseudofunctor)
    (k : Cell(U.X,N.X;t.left.vcomp d.left,b.left))
    (c : Cell(Q.X,N.X;p.left.vcomp a.left,(u.left.vcomp t.left).vcomp d.left))
    (l : Cell(Q.X,L.X;u.left.vcomp x.left,X)) (r : Cell(Q.X,R.X;u.left.vcomp y.left,Y)) :
    ∃ z : StackOver.Hom Q (StackOver.twoFibreProduct a b),
      Nonempty (Cell(Q.X,M.X;z.left.vcomp (StackOver.twoFibreProductFst a b).left,p.left)) ∧
      Nonempty (Cell(Q.X,L.X;z.left.vcomp ((StackOver.twoFibreProductSnd a b).left.vcomp x.left),X)) ∧
      Nonempty (Cell(Q.X,R.X;z.left.vcomp ((StackOver.twoFibreProductSnd a b).left.vcomp y.left),Y)) := by
  let Z := StackOver.twoFibreProduct a b
  let f := StackOver.twoFibreProductFst a b
  let g := StackOver.twoFibreProductSnd a b
  have sq : IsTwoCartesian f.left g.left a.left b.left :=
    stackTwoFibreProductCartesianCell_isTwoCartesian a.left b.left
  obtain ⟨z,⟨v⟩,⟨w⟩⟩ := isTwoCartesian_lift_over_stack (V := Q.X) sq p.left u.left
    (c ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) u.left t.left d.left) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u.left k)
  have hz : z.vcomp Z.toBase = Q.toBase := by
    have hf : f.left.vcomp M.toBase = Z.toBase := Over.w f
    have hp : p.left.vcomp M.toBase = Q.toBase := Over.w p
    rw [← hf, ← hp]
    exact hom_schemeStack_eq_of_iso ((Bicategory.associator (B := SchPseudofunctor.{0})
      z f.left M.toBase).symm ≪≫ Bicategory.whiskerRightIso v _)
  exact ⟨Over.homMk z hz, ⟨v⟩,
    ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) z g.left x.left).symm ≪≫
      Bicategory.whiskerRightIso w _ ≪≫ l⟩,
    ⟨(Bicategory.associator (B := SchPseudofunctor.{0}) z g.left y.left).symm ≪≫
      Bicategory.whiskerRightIso w _ ≪≫ r⟩⟩

/-- Gluing data transport across an isomorphism of the resulting stable-map morphism. -/
theorem qrrGluingReplace 
    {Y : SmoothProjectiveComplexVariety} {β₁ β₂ γ : H₂(Y)}
    {m l k : ℕ} {i : Fin m} {j : Fin l} {e : OneNodeMarks i j ≃ Fin k}
    {Q : StackOver B₀} {x : StackOver.Hom Q M(Y,m,β₁)} {y : StackOver.Hom Q M(Y,l,β₂)}
    {p q : StackOver.Hom Q M(Y,k,γ)} (G : OneNodeCutGluing Y i j e x y p)
    (v : Cell(Q.X,M(Y,k,γ).X;q.left,p.left)) : Nonempty (OneNodeCutGluing Y i j e x y q) := by
  exact cutGluingTransport (Q := Q) (Q' := Q) (x := x) (y := y) (g := p)
    (x' := x) (y' := y) (g' := q) (𝟙 Q.toOver)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) x.left)
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) y.left)
    ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p.left) ≪≫ v.symm) G

/-- Compatible gluings lift to the base change of the ambient node immersion, preserving the wide gluing and both projections. -/
theorem qrrCutLift 
    {h : x₁ ≠ 0 ∨ 3 ≤ I.card+1} (s : ForgettingMarkedSection F (I.card+1) x₁ h (Fin.last I.card))
    {a : StackOver.Hom M(F,I.card+1,x₁) M(A,I.card+1,d₁)}
    {b : StackOver.Hom M(F,Iᶜ.card+2,x₂) M(A,Iᶜ.card+2,d₂)}
    (u : StackOver.Hom C.stack D.U)
    (l : Cell(C.stack.X,M(A,I.card+1,d₁).X;u.left.vcomp D.left.left,C.first.left.vcomp a.left))
    (r : Cell(C.stack.X,M(A,Iᶜ.card+2,d₂).X;u.left.vcomp D.right.left,C.second.left.vcomp b.left))
    (p : StackOver.Hom C.stack M(F,n+2,β))
    (G : OneNodeCutGluing F (Fin.last (I.card+1)) 0 D.marks
      (show C.stack.toOver ⟶ M(F,I.card+2,x₁).toOver from C.first ≫ s.hom) C.second p)
    (c : Cell(C.stack.X,M(A,n+2,d₁+d₂).X;p.left.vcomp D.post.left,
      (u.left.vcomp D.toWide.left).vcomp D.glue.left)) :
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
  obtain ⟨k⟩ := D.node_eq
  obtain ⟨z,⟨v⟩,L,R⟩ := qrrPairLift D.post D.node D.toWide D.glue D.left D.right p u
    (C.first.left.vcomp a.left) (C.second.left.vcomp b.left) k c l r
  exact ⟨z, qrrGluingReplace (q := show C.stack.toOver ⟶ M(F,n+2,β).toOver from
    z ≫ StackOver.twoFibreProductFst D.post D.node) G v, L, R⟩

end HodgeAtoms
