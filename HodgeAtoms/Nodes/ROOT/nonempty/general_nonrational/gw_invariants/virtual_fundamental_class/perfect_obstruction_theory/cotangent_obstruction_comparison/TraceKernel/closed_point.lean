module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroBaseChangedPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.diagonal_square_cells

public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option hygiene false in
set_option quotPrecheck false in
local notation "Fst" f:max g:max => TauCeti.Stack.twoFiberProduct.fst.{u+1,u} f g
set_option hygiene false in
set_option quotPrecheck false in
local notation "Snd" f:max g:max => TauCeti.Stack.twoFiberProduct.snd.{u+1,u} f g

set_option backward.isDefEq.respectTransparency false in
/-- Compare the canonical closed point of a test problem over a chart with a
compatible point of the curve, preserving its projection to the moduli stack. -/
theorem traceKernel_closed_point
    {M B C : StackInGroupoids.{u}} {U V : Scheme.{u}}
    (p : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (q : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (j : U ⟶ V) (g : Rep U ⟶ M.toSchPseudofunctor)
    (h : Rep V ⟶ B.toSchPseudofunctor) (γ : g ≫ p ≅ schemeStackMap j ≫ h)
    (c : Rep V ⟶ C.toSchPseudofunctor) (δ : c ≫ q ≅ h)
    (L : Rep U ⟶ TauCeti.Stack.twoFiberProduct.{u+1,u} p q)
    (f : L ≫ Fst p q ≅ g) (b : L ≫ Snd p q ≅ schemeStackMap j ≫ c) :
    let i : Rep U ⟶ Rep V := schemeStackMap j
    let π := Fst p q
    let ρ := Snd p q
    let l := Fst p h
    let s := Snd p h
    let θ : l ≫ p ≅ (s ≫ c) ≫ q :=
      twoFibreProductComm.{u,u+1} p h ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) s δ.symm ≪≫ (α_ s c q).symm
    let m := twoFibreProductLift.{u,u+1,u,u+1} p q l (s ≫ c) θ
    let ε := twoFibreProductLift_fstIso.{u,u+1,u,u+1} p q l (s ≫ c) θ
    let t := squareZeroBaseChangedPoint (X := M) (S := B) j p g h γ
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) f p ≪≫ γ =
      (α_ L π p) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) L (twoFibreProductComm.{u,u+1} p q) ≪≫
      (α_ L ρ q).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) b q ≪≫
      (α_ i c q) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i δ →
    ∃ e : t.1 ≫ m ≅ L,
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) e π ≪≫ f =
        (α_ t.1 m π) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t.1 ε ≪≫ t.2.1 := by
  intro i π ρ l s θ m ε t hc
  let η := twoFibreProductLift_sndIso.{u,u+1,u,u+1} p q l (s ≫ c) θ
  let A : (t.1 ≫ m) ≫ π ≅ g :=
    (α_ t.1 m π) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t.1 ε ≪≫ t.2.1
  let E : (t.1 ≫ m) ≫ ρ ≅ i ≫ c :=
    (α_ t.1 m ρ) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t.1 η ≪≫
      (α_ t.1 s c).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) t.2.2 c
  obtain ⟨e, he, -⟩ := exists_iso_of_whiskerRight_isos (𝓑 := SchPseudofunctor.{u})
    (comm := twoFibreProductComm.{u,u+1} p q)
    (μA := A ≪≫ f.symm) (μB := E ≪≫ b.symm)
    (twoFibreProduct_universal.{u,u+1,u,u+1} (C := Scheme.{u}) p q (Rep U)).2 (by
      ext u x
      let P := (p.app u).toFunctor
      let Q := (q.app u).toFunctor
      let T := (h.app u).toFunctor
      let R := (c.app u).toFunctor
      let v := (t.1.app u).toFunctor.obj x
      let z := (L.app u).toFunctor.obj x
      let α := (t.2.1.hom.as.app u).toNatTrans.app x
      let β := (t.2.2.hom.as.app u).toNatTrans.app x
      let Δ := (δ.hom.as.app u).toNatTrans
      let Γ := (γ.hom.as.app u).toNatTrans.app x
      let F : z.fst ≅ (g.app u).toFunctor.obj x :=
        ⟨(f.hom.as.app u).toNatTrans.app x, (f.inv.as.app u).toNatTrans.app x,
          congrArg (fun y => (y.as.app u).toNatTrans.app x) f.hom_inv_id,
          congrArg (fun y => (y.as.app u).toNatTrans.app x) f.inv_hom_id⟩
      let d : z.snd ≅ ((i ≫ c).app u).toFunctor.obj x :=
        ⟨(b.hom.as.app u).toNatTrans.app x, (b.inv.as.app u).toNatTrans.app x,
          congrArg (fun y => (y.as.app u).toNatTrans.app x) b.hom_inv_id,
          congrArg (fun y => (y.as.app u).toNatTrans.app x) b.inv_hom_id⟩
      have ht := congrArg (fun a => (a.as.app u).toNatTrans.app x)
        (squareZeroBaseChangedPoint_comm (X := M) (S := B) j p g h γ)
      have hl := congrArg (fun a => (a.hom.as.app u).toNatTrans.app x) hc
      change P.map α ≫ Γ = 𝟙 _ ≫ v.iso.hom ≫ 𝟙 _ ≫ T.map β at ht
      change P.map F.hom ≫ Γ = 𝟙 _ ≫ z.iso.hom ≫ 𝟙 _ ≫ Q.map d.hom ≫ 𝟙 _ ≫ Δ.app _ at hl
      change P.map ((𝟙 _ ≫ (ε.hom.as.app u).toNatTrans.app v ≫ α) ≫ F.inv) ≫ 𝟙 _ ≫ z.iso.hom ≫ 𝟙 _ =
        𝟙 _ ≫ (v.iso.hom ≫ (δ.inv.as.app u).toNatTrans.app v.snd ≫ 𝟙 _) ≫
          𝟙 _ ≫ Q.map ((𝟙 _ ≫ (η.hom.as.app u).toNatTrans.app v ≫ 𝟙 _ ≫ R.map β) ≫ d.inv)
      erw [twoFibreProductLift_fstIso_hom_app.{u,u+1,u,u+1} p q l (s ≫ c) θ u v,
        twoFibreProductLift_sndIso_hom_app.{u,u+1,u,u+1} p q l (s ≫ c) θ u v]
      simp only [Category.id_comp, Category.comp_id] at ht hl ⊢
      have hn := (δ.inv.as.app u).toNatTrans.naturality β
      change T.map β ≫ _ = _ ≫ Q.map (R.map β) at hn
      have hf := (P.mapIso F).inv_hom_id
      have hd := (Q.mapIso d).hom_inv_id
      have hδ := congrArg (fun a => (a.as.app u).toNatTrans.app ((i.app u).toFunctor.obj x)) δ.hom_inv_id
      change Δ.app _ ≫ (δ.inv.as.app u).toNatTrans.app _ = 𝟙 _ at hδ
      simp only [Functor.mapIso_hom, Functor.mapIso_inv] at hf hd
      have heq := congrArg (fun a => P.map F.inv ≫ a) hl
      erw [← Category.assoc, hf, Category.id_comp] at heq
      erw [P.map_comp, Q.map_comp, Category.assoc, Category.assoc,
        Category.id_comp (R.map β), ← reassoc_of% hn, ← reassoc_of% ht, heq]
      simp only [Category.assoc]
      erw [reassoc_of% hδ, hd, Category.comp_id])
  refine ⟨e, Iso.ext ?_⟩
  change e.hom ▷ π ≫ f.hom = A.hom
  erw [he, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
