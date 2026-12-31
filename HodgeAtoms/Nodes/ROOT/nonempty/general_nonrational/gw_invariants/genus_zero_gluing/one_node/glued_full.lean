module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_pair_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_closed
import HodgeAtoms.Nodes.def.qrr_flow.grr.node_glue_full
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_node
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_pieces
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_restrict
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_family
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_vertical
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_lift
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The square of a scheme over the base. -/
local notation "sq(" Y ")" => Over.mk (pullback.fst (Over.hom Y) (Over.hom Y) ≫ Over.hom Y)
/-- The value of the stable maps at the mark `i`. -/
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))
/-- The map from the matched stack to `X` given by `x` on `P`. -/
local notation "matched(" test "," ι "," x "," X ")" =>
  ((show (StackOver.twoFibreProduct test ι).toOver ⟶ StackOver.toOver X from
    StackOver.twoFibreProductFst test ι ≫ x) : StackOver.Hom (StackOver.twoFibreProduct test ι) X)
open CategoryTheory.Pseudofunctor (CoGrothendieck)

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)}
    {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {P Q D : StackOver (Spec (.of ℂ))}
    (x : StackOver.Hom P M(Y,n₁,β₁)) (y : StackOver.Hom P M(Y,n₂,β₂))
    (hPcart : IsTwoCartesian x.left y.left M(Y,n₁,β₁).toBase M(Y,n₂,β₂).toBase)
    {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂} {T : PrestableTheory Y k β}
    (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (a₁ : StackOver.Hom D T₁.base) (a₂ : StackOver.Hom D T₂.base)
    (hDcart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (test : StackOver.Hom P (schemeOverStack sq(Y.over)))
    (i : StackOver.Hom (schemeOverStack Y.over) (schemeOverStack sq(Y.over)))
    (hi : i.left = schemeStackMap (pullback.lift (𝟙 Y.over.left) (𝟙 Y.over.left) rfl))
    (j : StackOver.Hom Q (StackOver.twoFibreProduct test i)) (hj : j.left.IsFiberwiseEquiv)
    (x' : StackOver.Hom Q M(Y,n₁,β₁)) (y' : StackOver.Hom Q M(Y,n₂,β₂)) (g : StackOver.Hom Q M(Y,k,β))
    (hx'cell : Nonempty (Cell(Q.X, M(Y,n₁,β₁).X; j.left.vcomp matched(test,i,x,M(Y,n₁,β₁)).left, x'.left)))
    (hy'cell : Nonempty (Cell(Q.X, M(Y,n₂,β₂).X; j.left.vcomp matched(test,i,y,M(Y,n₂,β₂)).left, y'.left)))
    (G : OneNodeCutGluing Y i₁ i₂ e x' y' g) (q : StackOver.Hom Q D) (γ : StackOver.Hom D T.base)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (e₁ : Cell(Q.X, T₁.B; x'.left.vcomp T₁.p, q.left.vcomp a₁.left))
    (e₂ : Cell(Q.X, T₂.B; y'.left.vcomp T₂.p, q.left.vcomp a₂.left))
    (c : Cell(Q.X, T.B; g.left.vcomp T.p, q.left.vcomp γ.left)) (hcell : IsGluedCell μ μ₁ μ₂ G H e₁ e₂ c)

/-- The maps of the two domains determine an arrow of the glued stable maps. -/
theorem gluedMaps_arrow {S : Scheme.{0}} {r t : Q.X.toSchPseudofunctor.obj ⟨op S⟩}
    (p : r ⟶ t) (α : (g.left.app ⟨op S⟩).toFunctor.obj r ⟶ (g.left.app ⟨op S⟩).toFunctor.obj t)
    (hl : (stableMapCurve Y n₁ β₁).map ((CoGrothendieck.ι _ S).map
        ((x'.left.app ⟨op S⟩).toFunctor.map p)) ≫ (G.glue (CoGrothendieck.mk S t)).left =
      (G.glue (CoGrothendieck.mk S r)).left ≫
        (stableMapCurve Y k β).map ((CoGrothendieck.ι _ S).map α))
    (hr : (stableMapCurve Y n₂ β₂).map ((CoGrothendieck.ι _ S).map
        ((y'.left.app ⟨op S⟩).toFunctor.map p)) ≫ (G.glue (CoGrothendieck.mk S t)).right =
      (G.glue (CoGrothendieck.mk S r)).right ≫
        (stableMapCurve Y k β).map ((CoGrothendieck.ι _ S).map α)) :
    (g.left.app ⟨op S⟩).toFunctor.map p = α := by
  have fm {m : ℕ} {βm : H₂(Y)} (a : StackOver.Hom Q M(Y,m,βm)) :
      markedMapCurveMap ((CoGrothendieck.map a.left ⋙ stableMapFamily Y m βm).map
        ((CoGrothendieck.ι _ S).map p)) =
        (stableMapCurve Y m βm).map ((CoGrothendieck.ι _ S).map
          ((a.left.app ⟨op S⟩).toFunctor.map p)) :=
    congrArg (fun v => markedMapCurveMap ((stableMapFamily Y m βm).map v))
      (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι a.left S p)
  let Ig := CoGrothendieck.ι M(Y,k,β).X.toSchPseudofunctor S
  haveI := (qrrStableMapFamilyFullyFaithful Y k β).2
  haveI : Ig.Faithful := coGrothendieckIota_faithful _ _
  apply (Ig ⋙ stableMapFamily Y k β).map_injective
  apply qrrGluedFull (G.glue (CoGrothendieck.mk S r))
  · exact Over.OverMorphism.ext ((stableMapFamily_iota_map_base_left_eqToHom Y k β S
      ((g.left.app ⟨op S⟩).toFunctor.map p)).choose_spec.trans
        (stableMapFamily_iota_map_base_left_eqToHom Y k β S α).choose_spec.symm)
  · have hh := G.left_comm ((CoGrothendieck.ι _ S).map p)
    rw [fm g, fm x'] at hh
    exact hh.trans hl
  · have hh := G.right_comm ((CoGrothendieck.ι _ S).map p)
    rw [fm g, fm y'] at hh
    exact hh.trans hr

include hPcart hi hj hx'cell hy'cell hDcart hcell in
/-- Every compatible pair of arrows on the glued map and the ordered cut lifts. -/
theorem gluedMaps_full (S : Scheme.{0}) :
    ((twoFibreProductLift.{0, 1} T.p γ.left g.left q.left c).app ⟨op S⟩).toFunctor.Full := by
  constructor
  intro r t φ
  let z := CoGrothendieck.mk S r
  let w := CoGrothendieck.mk S t
  let I := CoGrothendieck.ι Q.X.toSchPseudofunctor S
  let Ig := CoGrothendieck.ι M(Y,k,β).X.toSchPseudofunctor S
  let α := φ.fst
  let δ := φ.snd
  let f := (Ig ⋙ stableMapFamily Y k β).mapIso (asIso α)
  have hf : ∃ h, f.hom.base.left = eqToHom h :=
    stableMapFamily_iota_map_base_left_eqToHom Y k β S α
  have hw : (T.p.app ⟨op S⟩).toFunctor.map α ≫ (c.hom.as.app ⟨op S⟩).toNatTrans.app t =
      (c.hom.as.app ⟨op S⟩).toNatTrans.app r ≫ (γ.left.app ⟨op S⟩).toFunctor.map δ := by
    have h := φ.w
    simp only [twoFibreProductLift_app_obj_iso_hom, twoFibreProductLift_app_obj_fst,
      twoFibreProductLift_app_obj_snd, eqToHom_refl, Category.id_comp, Category.comp_id] at h
    exact h
  obtain ⟨L, isoL, isoL', natL, injL, mapL⟩ :=
    verticalCurveTransport μ γ.left (d := (q.left.app ⟨op S⟩).toFunctor.obj r)
      (d' := (q.left.app ⟨op S⟩).toFunctor.obj t)
      (x := (g.left.app ⟨op S⟩).toFunctor.obj r) (x' := (g.left.app ⟨op S⟩).toFunctor.obj t)
      ((c.hom.as.app ⟨op S⟩).toNatTrans.app r) ((c.hom.as.app ⟨op S⟩).toNatTrans.app t)
  obtain ⟨L₁, isoL₁, isoL₁', natL₁, injL₁, mapL₁⟩ :=
    verticalCurveTransport μ₁ a₁.left (d := (q.left.app ⟨op S⟩).toFunctor.obj r)
      (d' := (q.left.app ⟨op S⟩).toFunctor.obj t)
      (x := (x'.left.app ⟨op S⟩).toFunctor.obj r) (x' := (x'.left.app ⟨op S⟩).toFunctor.obj t)
      ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app r) ((e₁.hom.as.app ⟨op S⟩).toNatTrans.app t)
  obtain ⟨L₂, isoL₂, isoL₂', natL₂, injL₂, mapL₂⟩ :=
    verticalCurveTransport μ₂ a₂.left (d := (q.left.app ⟨op S⟩).toFunctor.obj r)
      (d' := (q.left.app ⟨op S⟩).toFunctor.obj t)
      (x := (y'.left.app ⟨op S⟩).toFunctor.obj r) (x' := (y'.left.app ⟨op S⟩).toFunctor.obj t)
      ((e₂.hom.as.app ⟨op S⟩).toNatTrans.app r) ((e₂.hom.as.app ⟨op S⟩).toNatTrans.app t)
  have hL : (L δ).hom = markedMapCurveMap f.hom := mapL α δ hw
  let η := (CoGrothendieck.ι D.X.toSchPseudofunctor S).map δ
  have hc₁ := hcell.left z
  have hc₂ := hcell.right z
  have hc₁' := hcell.left w
  have hc₂' := hcell.right w
  rw [← Category.assoc] at hc₁ hc₂ hc₁' hc₂'
  have square {A B C D A' B' C' D' : Scheme.{0}ᵒᵖ ⥤ Type}
      (a : A ⟶ A') (b : B ⟶ B') (p : A ⟶ B) (p' : A' ⟶ B')
      (e : A ⟶ C) (e' : A' ⟶ C') (i : B ⟶ D) (i' : B' ⟶ D')
      (l : C ⟶ D) (l' : C' ⟶ D') (u : C ⟶ C') (v : D ⟶ D')
      (hi' : IsIso i') (h : e ≫ l = p ≫ i) (h' : e' ≫ l' = p' ≫ i')
      (ha : a ≫ e' = e ≫ u) (hb : b ≫ i' = i ≫ v) (hl : l ≫ v = u ≫ l') :
      a ≫ p' = p ≫ b := by
    apply (cancel_mono i').mp
    rw [Category.assoc, ← h', ← Category.assoc, ha, Category.assoc, ← hl,
      ← Category.assoc, h, Category.assoc, ← hb, Category.assoc]
  have htotal := natL δ
  rw [hL] at htotal
  have hl : (L₁ δ).hom ≫ (G.glue w).left = (G.glue z).left ≫ markedMapCurveMap f.hom := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    exact square _ _ _ _ _ _ _ _ _ _ _ _ isoL' hc₁ hc₁' (natL₁ δ) htotal (H.left_comm η)
  have hr : (L₂ δ).hom ≫ (G.glue w).right = (G.glue z).right ≫ markedMapCurveMap f.hom := by
    apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp]
    exact square _ _ _ _ _ _ _ _ _ _ _ _ isoL' hc₂ hc₂' (natL₂ δ) htotal (H.right_comm η)
  obtain ⟨⟨s, hs, es⟩, ⟨u, hu, eu⟩⟩ := qrrGluedLeftArrow (G.glue z) (G.glue w) f
    (L₁ δ) (L₂ δ) hl hr (qrrGluedNode _ _ _ _ _ hl hr)
  haveI := (qrrStableMapFamilyFullyFaithful Y n₁ β₁).1
  haveI := (qrrStableMapFamilyFullyFaithful Y n₂ β₂).1
  obtain ⟨s', hs'⟩ := exists_stableMapFamily_iota_map_eq_of_base_left_eqToHom Y n₁ β₁ S
    (x := (x'.left.app ⟨op S⟩).toFunctor.obj r) (y := (x'.left.app ⟨op S⟩).toFunctor.obj t)
    s (by rw [hs]; exact qrrVerticalBase _ _ _ (G.baseLeft z) (G.baseLeft w) hf)
  obtain ⟨u', hu'⟩ := exists_stableMapFamily_iota_map_eq_of_base_left_eqToHom Y n₂ β₂ S
    (x := (y'.left.app ⟨op S⟩).toFunctor.obj r) (y := (y'.left.app ⟨op S⟩).toFunctor.obj t)
    u (by rw [hu]; exact qrrVerticalBase _ _ _ (G.baseRight z) (G.baseRight w) hf)
  obtain ⟨p, ps, pu⟩ := matchingPairLift x y hPcart test i hi j hj x' y' hx'cell hy'cell S r t s' u'
  refine ⟨p, CategoricalPullback.hom_ext ?_ ?_⟩
  · refine gluedMaps_arrow x' y' g G p α ?_ ?_
    · rw [ps]
      have h : (stableMapCurve Y n₁ β₁).map ((CoGrothendieck.ι _ S).map s') =
          (L₁ δ).hom := (congrArg markedMapCurveMap hs').trans es
      exact (congrArg (· ≫ (G.glue w).left) h).trans hl
    · rw [pu]
      have h : (stableMapCurve Y n₂ β₂).map ((CoGrothendieck.ι _ S).map u') =
          (L₂ δ).hom := (congrArg markedMapCurveMap hu').trans eu
      exact (congrArg (· ≫ (G.glue w).right) h).trans hr
  · let d := (q.left.app ⟨op S⟩).toFunctor.map p
    show d = δ
    apply (qrrMatchingLift hDcart S _ _ ((a₁.left.app ⟨op S⟩).toFunctor.map δ)
      ((a₂.left.app ⟨op S⟩).toFunctor.map δ)).unique _ ⟨rfl, rfl⟩
    constructor
    · apply injL₁
      have h := mapL₁ ((x'.left.app ⟨op S⟩).toFunctor.map p) d
        ((e₁.hom.as.app ⟨op S⟩).toNatTrans.naturality p)
      rw [ps] at h
      exact h.trans ((congrArg markedMapCurveMap hs').trans es)
    · apply injL₂
      have h := mapL₂ ((y'.left.app ⟨op S⟩).toFunctor.map p) d
        ((e₂.hom.as.app ⟨op S⟩).toNatTrans.naturality p)
      rw [pu] at h
      exact h.trans ((congrArg markedMapCurveMap hu').trans eu)

end HodgeAtoms.Stack
