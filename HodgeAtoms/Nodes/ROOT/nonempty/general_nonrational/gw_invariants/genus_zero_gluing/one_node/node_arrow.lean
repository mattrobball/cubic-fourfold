module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_carries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_class
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension

public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.effective_descent.cg_hom_comp_iota_map
import HodgeAtoms.Nodes.def.stack_layer.cogrothendieck_map_iso
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_product_full
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_curve_restrict

import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.is_groupoid
public section
open CategoryTheory.Pseudofunctor (CoGrothendieck)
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
/-- The node of the curves glued over `D`, as a map to the universal prestable curve. -/
local notation "node(" N "," γ "," T ")" => Pseudofunctor.StrongTrans.vcomp
  (Pseudofunctor.StrongTrans.vcomp (OneNodeFamily.s N) (OneNodeFamily.l N))
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (Over.Hom.left γ) (PrestableTheory.q T))

variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
  {e : OneNodeMarks i₁ i₂ ≃ Fin k} {T₁ : PrestableTheory Y n₁ β₁} {T₂ : PrestableTheory Y n₂ β₂}
  {T : PrestableTheory Y k β} {D : StackOver (Spec (.of ℂ))}
  {γ : StackOver.Hom D T.base} {a₁ : StackOver.Hom D T₁.base} {a₂ : StackOver.Hom D T₂.base}

theorem oneNodePoint_lifts (μ : T.CurveModel) (μ₁ : T₁.CurveModel) (μ₂ : T₂.CurveModel)
    (cart : IsTwoCartesian a₁.left a₂.left T₁.base.toBase T₂.base.toBase)
    (H : OneNodeCurveCutGluing (F := D.X.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁.left μ₁.b) (Pseudofunctor.StrongTrans.vcomp a₂.left μ₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ.left μ.b))
    (N : OneNodeFamily (pulledCurves γ.left T.q) (pulledCurves a₁.left T₁.q) (pulledCurves a₂.left T₂.q)) :
    let u : StackInGroupoids.Hom D.X T.C := node(N,γ,T)
    ∀ {X Y : Scheme.{0}} (i : X ⟶ Y), Surjective i →
      ∀ (x y : D.X.toSchPseudofunctor.obj ⟨op Y⟩)
        (b : (u.app ⟨op Y⟩).toFunctor.obj x ⟶ (u.app ⟨op Y⟩).toFunctor.obj y)
        (g : (D.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x ⟶
          (D.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj y),
        (u.app ⟨op X⟩).toFunctor.map g ≫ (u.naturality i.op.toLoc).hom.toNatTrans.app y =
          (u.naturality i.op.toLoc).hom.toNatTrans.app x ≫
            (T.C.toSchPseudofunctor.map i.op.toLoc).toFunctor.map b →
        ∃ k : x ⟶ y, (u.app ⟨op Y⟩).toFunctor.map k = b := by
  intro u W S i hi x y b g hg
  let {X Y : SchPseudofunctor.{0}} : Category (Pseudofunctor.StrongTrans X Y) := Bicategory.homCategory X Y
  let z := N.s.vcomp N.l
  have hz : z.vcomp (pulledCurves γ.left T.q) ≅ 𝟙 D.X.toSchPseudofunctor :=
    Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) N.s N.overL.symm ≪≫ N.sectionL.symm
  have c : u.vcomp T.q ≅ γ.left :=
    Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) z (twoFibreProductComm γ.left T.q).symm ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) _ _ _).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) hz γ.left ≪≫ Bicategory.leftUnitor (B := SchPseudofunctor.{0}) _
  let V := T.q.vcomp μ.b
  let F := γ.left.vcomp μ.b
  let δ : u.vcomp V ≅ F := (Bicategory.associator (B := SchPseudofunctor.{0}) u T.q μ.b).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c μ.b
  let t := LocallyDiscrete.mk (op S)
  let j := Cat.Hom.toNatIso (show (u.vcomp V).app t ≅ F.app t from
    { hom := δ.hom.as.app t, inv := δ.inv.as.app t
      hom_inv_id := congrArg (fun r => r.as.app t) δ.hom_inv_id
      inv_hom_id := congrArg (fun r => r.as.app t) δ.inv_hom_id })
  let v := (V.app t).toFunctor
  have vf : v.Faithful := by
    let E := (μ.c.app t).toFunctor.prod' ((T.q.vcomp T.base.toBase).app t).toFunctor
    have : E.IsEquivalence := μ.curve_equiv t
    have := markedCurveStack_isGroupoid k (op S)
    constructor
    intro a a' f f' h
    apply E.map_injective
    apply Prod.ext
    · change (μ.c.app t).toFunctor.map f = (μ.c.app t).toFunctor.map f'
      apply CategoryTheory.Functor.Elements.hom_ext
      apply (cancel_epi ((μ.comm.hom.as.app t).toNatTrans.app a)).mp
      exact ((μ.comm.hom.as.app t).toNatTrans.naturality f).symm.trans
        ((congrArg (· ≫ (μ.comm.hom.as.app t).toNatTrans.app a') h).trans
          ((μ.comm.hom.as.app t).toNatTrans.naturality f'))
    · let r : ULift.{1} (Discrete (S ⟶ Spec (.of ℂ))) := (E.obj a).2
      let r' : ULift.{1} (Discrete (S ⟶ Spec (.of ℂ))) := (E.obj a').2
      exact Subsingleton.elim (α := r.down ⟶ r'.down) _ _
  let b' : (F.app t).toFunctor.obj x ⟶ (F.app t).toFunctor.obj y :=
    j.inv.app x ≫ v.map b ≫ j.hom.app y
  let w := CoGrothendieck.mk W ((D.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x)
  let p : w ⟶ CoGrothendieck.mk S x := ⟨i, 𝟙 _⟩
  let q : w ⟶ CoGrothendieck.mk S y := ⟨i, g⟩
  have hp : (CoGrothendieck.map u).map p ≫ (CoGrothendieck.ι T.C.toSchPseudofunctor S).map b =
      (CoGrothendieck.map u).map q := by
    refine (cgHom_comp_ι_map i _ b).trans ?_
    apply congrArg (fun m => CoGrothendieck.Hom.mk (X := (CoGrothendieck.map u).obj w)
      (Y := (CoGrothendieck.map u).obj (CoGrothendieck.mk S y)) i m)
    change ((u.app ⟨op W⟩).toFunctor.map (𝟙 _) ≫ _) ≫ _ = _
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
    exact hg.symm
  have hv : (CoGrothendieck.map (u.vcomp V)).map p ≫
      (CoGrothendieck.ι (markedCurveStack k) S).map (v.map b) =
      (CoGrothendieck.map (u.vcomp V)).map q := by
    have h := congrArg (CoGrothendieck.map V).map hp
    rw [Functor.map_comp, Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι] at h
    exact (congrArg (· ≫ _) (coGrothendieck_map_comp_map u V p)).trans
      (h.trans (coGrothendieck_map_comp_map u V q).symm)
  have hF : (CoGrothendieck.map F).map p ≫ (CoGrothendieck.ι (markedCurveStack k) S).map b' =
      (CoGrothendieck.map F).map q := by
    let e := coGrothendieckMapIso δ
    apply (cancel_epi (e.hom.app w)).mp
    rw [← Category.assoc, ← e.hom.naturality p, ← e.hom.naturality q, ← hv, Category.assoc, Category.assoc]
    apply congrArg (_ ≫ ·)
    simp only [e, coGrothendieckMapIso_hom_app]
    change (CoGrothendieck.ι (markedCurveStack k) S).map (j.hom.app x) ≫ _ =
      _ ≫ (CoGrothendieck.ι (markedCurveStack k) S).map (j.hom.app y)
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    simp only [b', Iso.hom_inv_id_app_assoc]
  have base : (D.toBase.app t).toFunctor.obj x ⟶ (D.toBase.app t).toFunctor.obj y := by
    rw [← show γ.left.vcomp T.base.toBase = D.toBase from Over.w γ]
    apply (T.base.toBase.app t).toFunctor.map
    exact (c.inv.as.app t).toNatTrans.app x ≫ (T.q.app t).toFunctor.map b ≫
      (c.hom.as.app t).toNatTrans.app y
  obtain ⟨f, hf⟩ := oneNodeProduct_full μ μ₁ μ₂ cart H x y b' base
    (oneNodeCurve_restrict μ μ₁ μ₂ H x y b' w p q hi rfl hF)
  refine ⟨f, v.map_injective ?_⟩
  apply (cancel_mono (j.hom.app y)).mp
  exact (j.hom.naturality f).trans (by rw [hf]; simp only [b', Iso.hom_inv_id_app_assoc])

end HodgeAtoms.Stack
