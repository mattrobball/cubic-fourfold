module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.scheme_power_dup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_pull
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_scheme
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell

/-! # The value of a stable map at the node

The value at the extra marking of the stable maps of a node datum, compared with the value at the
two markings that are glued. -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)
/-- Postcomposition with a map `j` of targets takes the value at a marking to its image under `j`. -/
theorem qrrFlowGRRPostcomp_value {Y A : SmoothProjectiveComplexVariety} {j : Y.over ⟶ A.over}
    {n : ℕ} {β : H₂(Y)} {d : H₂(A)} {g : StackOver.Hom M(Y,n,β) M(A,n,d)}
    (h : QrrFlowGRRPostcomp j g) (i : Fin n) :
    (g.left ≫ ev(A,n,d,i) : M(Y,n,β).X.toSchPseudofunctor ⟶ (schemeStack A.scheme).toSchPseudofunctor) =
      ev(Y,n,β,i) ≫ schemeStackMap j.left := by
  apply strongTrans_eq_of_pt
  intro T q
  exact (qrrFlowGRRPostcomp_evaluation h i T q).symm.trans
    (pt_schemeStackMap_apply j.left ((ev(Y,n,β,i).app ⟨op T⟩).toFunctor.obj q)).symm

/-- The value at the extra marking on a marked section is the value at the old marking. -/
theorem qrrFlowGRRSection_evaluation (Y : SmoothProjectiveComplexVariety) (n : ℕ) (β : H₂(Y))
    (stable : β ≠ 0 ∨ 3 ≤ n) (i : Fin n) (s : ForgettingMarkedSection Y n β stable i) :
    (s.hom.left ≫ ev(Y,n+1,β,0) : M(Y,n,β).X.toSchPseudofunctor ⟶
      (schemeStack Y.scheme).toSchPseudofunctor) = ev(Y,n,β,i) := by
  obtain ⟨dup, hd, he⟩ := forgettingMarkedSection_evaluationProduct Y n β stable i s
  have h : s.hom.left.vcomp (evaluationProductMorphism Y (n+1) β).left =
      (evaluationProductMorphism Y n β).left.vcomp dup.left := congrArg (fun u => u.left) he
  have hd' : dup.left.vcomp (schemeStackMap (WidePullback.π (fun _ : Fin (n+1) => Y.over.hom) 0)) =
      schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i) := by
    rw [hd, ← schemeStackMap_comp_eq]
    exact congrArg schemeStackMap (congrArg (fun u : schemePower Y.over n ⟶ Y.over => u.left)
      (schemePowerDup_proj_zero Y.over n i))
  apply strongTrans_eq_of_pt
  intro T q
  have h₁ := congrArg (fun t : StackInGroupoids.Hom M(Y,n,β).X (schemeStack (schemePower Y.over (n+1)).left) =>
    pt (yoneda.obj Y.scheme) (((schemeStackMap (WidePullback.π (fun _ : Fin (n+1) => Y.over.hom) 0)).app
      ⟨op T⟩).toFunctor.obj ((t.app ⟨op T⟩).toFunctor.obj q))) h
  have h₂ := congrArg (fun t : StackInGroupoids.Hom (schemeStack (schemePower Y.over n).left) (schemeStack Y.scheme) =>
    pt (yoneda.obj Y.scheme) ((t.app ⟨op T⟩).toFunctor.obj
      (((evaluationProductMorphism Y n β).left.app ⟨op T⟩).toFunctor.obj q))) hd'
  exact h₁.trans h₂

/-- The value at the extra marking at the node is the value at the marking that is glued. -/
theorem qrrFlowGRRNode_evaluation {A : SmoothProjectiveComplexVariety} {k m n : ℕ} {d₁ d₂ d : H₂(A)}
    {U W : StackOver B₀} {left : StackOver.Hom U M(A,k+1,d₁)}
    {wideLeft : StackOver.Hom W M(A,k+2,d₁)} {wideRight : StackOver.Hom W M(A,m+1,d₂)}
    {marks : OneNodeMarks (Fin.last (k+1)) (0 : Fin (m+1)) ≃ Fin (n+1)}
    (marks_extra : ∀ h, marks (.inl ⟨0, h⟩) = 0) {glue : StackOver.Hom W M(A,n+1,d)}
    (gluing : OneNodeCutGluing A (Fin.last (k+1)) 0 marks wideLeft wideRight glue)
    {stable : d₁ ≠ 0 ∨ 3 ≤ k + 1} (sec : ForgettingMarkedSection A (k+1) d₁ stable (Fin.last k))
    {toWide : StackOver.Hom U W}
    (toWide_left : Nonempty ((toWide.left ≫ wideLeft.left :
      U.X.toSchPseudofunctor ⟶ M(A,k+2,d₁).X.toSchPseudofunctor) ≅ left.left ≫ sec.hom.left))
    {node : StackOver.Hom U M(A,n+1,d)}
    (node_eq : Nonempty ((toWide.left ≫ glue.left :
      U.X.toSchPseudofunctor ⟶ M(A,n+1,d).X.toSchPseudofunctor) ≅ node.left)) :
    Nonempty ((node.left ≫ ev(A,n+1,d,0) :
      U.X.toSchPseudofunctor ⟶ (schemeStack A.scheme).toSchPseudofunctor) ≅
      left.left ≫ ev(A,k+1,d₁,Fin.last k)) := by
  obtain ⟨a⟩ := toWide_left
  obtain ⟨b⟩ := node_eq
  have h0 : (0 : Fin (k+2)) ≠ Fin.last (k+1) := (Fin.last_pos (n := k)).ne
  have hg : ((toWide.left ≫ glue.left) ≫ ev(A,n+1,d,0) :
      U.X.toSchPseudofunctor ⟶ (schemeStack A.scheme).toSchPseudofunctor) =
      (toWide.left ≫ wideLeft.left) ≫ ev(A,k+2,d₁,0) := by
    apply strongTrans_eq_of_pt
    intro T q
    have h := gluing.eval_left ⟨0, h0⟩ T ((toWide.left.app ⟨op T⟩).toFunctor.obj q)
    rw [marks_extra h0] at h
    exact (pt_schemeStackMap_apply _ _).trans (h.trans (pt_schemeStackMap_apply _ _).symm)
  have hs : ((left.left ≫ sec.hom.left) ≫ ev(A,k+2,d₁,0) :
      U.X.toSchPseudofunctor ⟶ (schemeStack A.scheme).toSchPseudofunctor) =
      left.left ≫ ev(A,k+1,d₁,Fin.last k) := by
    apply strongTrans_eq_of_pt
    intro T q
    exact congrArg (fun t : M(A,k+1,d₁).X.toSchPseudofunctor ⟶ (schemeStack A.scheme).toSchPseudofunctor =>
      pt (yoneda.obj A.scheme) ((t.app ⟨op T⟩).toFunctor.obj ((left.left.app ⟨op T⟩).toFunctor.obj q)))
      (qrrFlowGRRSection_evaluation A (k+1) d₁ stable (Fin.last k) sec)
  exact ⟨Bicategory.whiskerRightIso b.symm ev(A,n+1,d,0) ≪≫ eqToIso hg ≪≫
    Bicategory.whiskerRightIso a ev(A,k+2,d₁,0) ≪≫ eqToIso hs⟩

/-- Two maps to `F` with isomorphic composites to `A` are isomorphic. -/
theorem qrrFlowGRRValue_cancel {F A : Scheme.{0}} (j : F ⟶ A) [AlgebraicGeometry.IsClosedImmersion j]
    {Z : SchPseudofunctor.{0}} (f g : Z ⟶ (schemeStack F).toSchPseudofunctor)
    (α : Nonempty (f ≫ schemeStackMap j ≅ g ≫ schemeStackMap j)) : Nonempty (f ≅ g) := by
  obtain ⟨α⟩ := α
  refine cancel_fullyFaithful_iso f g (schemeStackMap j) (fun S => ?_) α
  obtain ⟨h₁, h₂⟩ := isClosedImmersion_fibrewise_fullyFaithful (schemeStackMap j)
    (schemeStackMap_isClosedImmersion j) S.as.unop
  exact @Functor.FullyFaithful.ofFullyFaithful _ _ _ _ _ h₂ h₁

/-- The value at the node of the stable maps to `F` is their value at the extra marking. -/
theorem QrrFlowGRRNodeDatum.nodeValue_iso {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    [AlgebraicGeometry.IsClosedImmersion j.left] {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1}
    {I : Finset (Fin n)} {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂) :
    Nonempty (((StackOver.twoFibreProductFst D.post D.node).left ≫ ev(F,n+2,β,0) :
      (StackOver.twoFibreProduct D.post D.node).X.toSchPseudofunctor ⟶
        (schemeStack F.scheme).toSchPseudofunctor) ≅ D.nodeValue) := by
  obtain ⟨v⟩ := D.nodeValue_eq
  obtain ⟨e⟩ := qrrFlowGRRNode_evaluation D.marks_extra D.gluing D.sec D.toWide_left D.node_eq
  obtain ⟨c⟩ := (stackTwoFibreProductCartesianCell_isTwoCartesian D.post.left D.node.left).twoCell
  let p : (StackOver.twoFibreProduct D.post D.node).X.toSchPseudofunctor ⟶
    M(F,n+2,β).X.toSchPseudofunctor := (StackOver.twoFibreProductFst D.post D.node).left
  let s : (StackOver.twoFibreProduct D.post D.node).X.toSchPseudofunctor ⟶
    D.U.X.toSchPseudofunctor := (StackOver.twoFibreProductSnd D.post D.node).left
  let c' : p ≫ D.post.left ≅ s ≫ D.node.left := c
  let w := ev(A,n+2,d₁+d₂,0)
  have h : p ≫ D.post.left ≫ w = p ≫ ev(F,n+2,β,0) ≫ schemeStackMap j.left :=
    congrArg (p ≫ ·) (qrrFlowGRRPostcomp_value D.isPost 0)
  refine qrrFlowGRRValue_cancel j.left _ _ ⟨?_⟩
  exact α_ p _ _ ≪≫ eqToIso h.symm ≪≫ (α_ p _ w).symm ≪≫ Bicategory.whiskerRightIso c' w ≪≫
    α_ s _ w ≪≫ Bicategory.whiskerLeftIso s e ≪≫ v.symm

/-- The bundle at the nodes, pulled back along a family of curves, is the bundle at the extra marking
restricted to the nodes of that family. -/
theorem qrrFlowGRRNode_bundle {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    [AlgebraicGeometry.IsClosedImmersion j.left] {n : ℕ} {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1}
    {I : Finset (Fin n)} {d₁ d₂ : H₂(A)} (D : QrrFlowGRRNodeDatum F A j n β stable I d₁ d₂)
    {C : StackOver B₀} (hC : IsSeparatedDMFiniteType C) (φ : StackOver.Hom C M(F,n+2,β))
    {g : StackOver.Hom C M(A,n+2,d₁+d₂)}
    (hZ₁ : IsSeparatedDMFiniteType (StackOver.twoFibreProduct g D.node))
    (ψ : StackOver.Hom (StackOver.twoFibreProduct g D.node) (StackOver.twoFibreProduct D.post D.node))
    (sq : IsTwoCartesian ψ.left (StackOver.twoFibreProductFst g D.node).left
      (StackOver.twoFibreProductFst D.post D.node).left φ.left)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme)) :
    Nonempty (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ψ.left
        (stackFiniteLocallyFree_pullback D.nodeValue E)) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
        (StackOver.twoFibreProductFst g D.node).left (stackFiniteLocallyFree_pullback φ.left
          (stackFiniteLocallyFree_pullback (evaluationProductMorphism F (n+2) β).left
            (stackFiniteLocallyFree_pullback
              (schemeStackMap (WidePullback.π (fun _ : Fin (n+2) => F.over.hom) 0)) E))))) := by
  obtain ⟨v⟩ := D.nodeValue_iso
  obtain ⟨c⟩ := sq.twoCell
  have hZ := twoFibreProduct_dmFiniteType D.hU (stableMapDMRealization_dm A (n+2) (d₁+d₂))
    (stableMapDMRealization_dm F (n+2) β) D.node D.post
  have hM := (stableMapDMRealization_dm F (n+2) β).1
  have hP := schemeStack_isDeligneMumford (schemePower F.over (n+2)).left
  have hF := schemeStack_isDeligneMumford F.scheme
  let ψ' : (StackOver.twoFibreProduct g D.node).X.toSchPseudofunctor ⟶
    (StackOver.twoFibreProduct D.post D.node).X.toSchPseudofunctor := ψ.left
  let f : (StackOver.twoFibreProduct g D.node).X.toSchPseudofunctor ⟶ C.X.toSchPseudofunctor :=
    (StackOver.twoFibreProductFst g D.node).left
  let p : (StackOver.twoFibreProduct D.post D.node).X.toSchPseudofunctor ⟶
    M(F,n+2,β).X.toSchPseudofunctor := (StackOver.twoFibreProductFst D.post D.node).left
  let φ' : C.X.toSchPseudofunctor ⟶ M(F,n+2,β).X.toSchPseudofunctor := φ.left
  let e : M(F,n+2,β).X.toSchPseudofunctor ⟶ (schemeStack (schemePower F.over (n+2)).left).toSchPseudofunctor :=
    (evaluationProductMorphism F (n+2) β).left
  let w : (schemeStack (schemePower F.over (n+2)).left).toSchPseudofunctor ⟶
    (schemeStack F.scheme).toSchPseudofunctor :=
      schemeStackMap (WidePullback.π (fun _ : Fin (n+2) => F.over.hom) 0)
  let c' : ψ' ≫ p ≅ f ≫ φ' := c
  let v' : p ≫ e ≫ w ≅ D.nodeValue := v
  let σ : ((f ≫ φ') ≫ e) ≫ w ≅ ψ' ≫ D.nodeValue :=
    α_ (f ≫ φ') e w ≪≫ Bicategory.whiskerRightIso c'.symm (e ≫ w) ≪≫ α_ ψ' p (e ≫ w) ≪≫
      Bicategory.whiskerLeftIso ψ' v'
  obtain ⟨i₀⟩ := qrrFlowGRRBundle_comp hZ₁.1 hZ.1 hF ψ' D.nodeValue (ψ' ≫ D.nodeValue) ⟨Iso.refl _⟩ E
  obtain ⟨i₁⟩ := qrrFlowGRRBundle_comp hZ₁.1 hC.1 hM f φ' (f ≫ φ') ⟨Iso.refl _⟩
    (stackFiniteLocallyFree_pullback e (stackFiniteLocallyFree_pullback w E))
  obtain ⟨i₂⟩ := qrrFlowGRRBundle_comp hZ₁.1 hM hP (f ≫ φ') e ((f ≫ φ') ≫ e) ⟨Iso.refl _⟩
    (stackFiniteLocallyFree_pullback w E)
  obtain ⟨i₃⟩ := qrrFlowGRRBundle_comp hZ₁.1 hP hF ((f ≫ φ') ≫ e) w (ψ' ≫ D.nodeValue) ⟨σ⟩ E
  exact ⟨i₀ ≪≫ i₃.symm ≪≫ i₂.symm ≪≫ i₁.symm⟩

end HodgeAtoms
