module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_mul

public noncomputable section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

variable {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)

set_option quotPrecheck false in
local notation "S(" x ", " r ")" =>
  (⟨(x).base, (L.scalar (x).base r).obj (x).fiber⟩ : P.CoGrothendieck)

set_option backward.isDefEq.respectTransparency false in
/-- Scaling a vertical arrow in a single fibre of a linear Picard stack is the fibre
inclusion of the scaled fibre morphism. -/
theorem normalSmallPentagon_scaledVertical
    {b : D} {X Y : P.obj ⟨op b⟩} (φ : X ⟶ Y)
    (s : O.obj.obj (op b))
    (h : s = O.obj.map (𝟙 b).op s) :
    normalPicardScaledArrowFrom L ((ι P b).map φ) s s h =
      (ι P b).map ((L.scalar b s).map φ) := by
  rw [normalPicardScaledArrowFrom_eq]
  refine Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  dsimp only [ι]
  rw [Functor.map_comp]
  have hmiddle :
      (L.scalar b s).map ((P.mapId ⟨op b⟩).inv.toNatTrans.app Y) ≫
          eqToHom (congrArg (fun a => (L.scalar b a).obj
            ((P.map (𝟙 b).op.toLoc).toFunctor.obj Y)) h) ≫
          (L.scalarRestriction (𝟙 b) s).inv.app Y =
        (P.mapId ⟨op b⟩).inv.toNatTrans.app ((L.scalar b s).obj Y) := by
    have hh : h = (O.obj.map_id_apply (op b) s).symm := Subsingleton.elim _ _
    subst hh
    set e0 := O.obj.map_id_apply (op b) s
    let Mhom := (P.mapId ⟨op b⟩).hom.toNatTrans.app ((L.scalar b s).obj Y)
    let Minv := (P.mapId ⟨op b⟩).inv.toNatTrans.app ((L.scalar b s).obj Y)
    let E0 := eqToHom (congrArg (fun a => (L.scalar b a).obj
      ((P.map (𝟙 b).op.toLoc).toFunctor.obj Y)) e0)
    let Eh := eqToHom (congrArg (fun a => (L.scalar b a).obj
      ((P.map (𝟙 b).op.toLoc).toFunctor.obj Y)) e0.symm)
    let Sinv := (L.scalar b s).map ((P.mapId ⟨op b⟩).inv.toNatTrans.app Y)
    let Shom := (L.scalar b s).map ((P.mapId ⟨op b⟩).hom.toNatTrans.app Y)
    let Rhom := (L.scalarRestriction (𝟙 b) s).hom.app Y
    let Rinv := (L.scalarRestriction (𝟙 b) s).inv.app Y
    have hrid : Rhom ≫ E0 ≫ Shom = Mhom := L.restriction_id b s Y
    have hE : E0 ≫ Eh = 𝟙 ((L.scalar b (O.obj.map (𝟙 b).op s)).obj
        ((P.map (𝟙 b).op.toLoc).toFunctor.obj Y)) := by
      dsimp [E0, Eh]
      rw [eqToHom_trans]
      have htr : (congrArg (fun a => (L.scalar b a).obj
          ((P.map (𝟙 b).op.toLoc).toFunctor.obj Y)) e0).trans
          (congrArg (fun a => (L.scalar b a).obj
          ((P.map (𝟙 b).op.toLoc).toFunctor.obj Y)) e0.symm) = rfl :=
        Subsingleton.elim _ _
      rw [htr, eqToHom_refl]
    have hSS : Shom ≫ Sinv = 𝟙 _ := by
      dsimp [Shom, Sinv]
      rw [← Functor.map_comp]
      have hmap : (P.mapId ⟨op b⟩).hom.toNatTrans.app Y ≫
          (P.mapId ⟨op b⟩).inv.toNatTrans.app Y = 𝟙 _ := by
        simp
      rw [hmap, CategoryTheory.Functor.map_id]
    have hRR : Rhom ≫ Rinv = 𝟙 _ := by
      dsimp [Rhom, Rinv]
      simp
    have hM' : Minv ≫ Mhom = 𝟙 _ := by
      dsimp [Minv, Mhom]
      simp
    have hcomp : Mhom ≫ (Sinv ≫ Eh ≫ Rinv) = 𝟙 _ := by
      rw [← hrid]
      simp only [Category.assoc]
      rw [← Category.assoc Shom Sinv (Eh ≫ Rinv), hSS]
      simp only [Category.id_comp]
      rw [← Category.assoc E0 Eh Rinv, hE]
      simp [hRR]
    calc Sinv ≫ Eh ≫ Rinv
        = (Minv ≫ Mhom) ≫ (Sinv ≫ Eh ≫ Rinv) := by rw [hM', Category.id_comp]
      _ = Minv ≫ (Mhom ≫ (Sinv ≫ Eh ≫ Rinv)) := by rw [Category.assoc]
      _ = Minv := by rw [hcomp, Category.comp_id]
  simp only [Category.assoc]
  rw [hmiddle]

set_option backward.isDefEq.respectTransparency false in
/-- Associativity of scalar multiplication in a single fibre lifts through the fibre
inclusion to the total category of a linear Picard stack, absorbing scalar casts. -/
theorem normalSmallPentagon_fibreTail
    (b0 : D) (xf : P.obj ⟨op b0⟩)
    (a_r a_s a_t a_rs a_st a_rst1 a_rst2 : O.obj.obj (op b0))
    (h_assoc : a_rst1 = a_rst2)
    (hm1 : a_rst1 = a_r * a_st)
    (hm3 : a_rst2 = a_rs * a_t)
    (hmin : a_st = a_s * a_t)
    (hmrs : a_rs = a_r * a_s) :
    (eqToHom (congrArg (fun a => (⟨b0, (L.scalar b0 a).obj xf⟩ : P.CoGrothendieck)) hm1) ≫
      (ι P b0).map ((L.scalarMul b0 a_r a_st).hom.app xf)) ≫
      (ι P b0).map ((L.scalar b0 a_r).map
        (eqToHom (congrArg (fun a => (L.scalar b0 a).obj xf) hmin) ≫
          (L.scalarMul b0 a_s a_t).hom.app xf)) =
    eqToHom (congrArg (fun a => (⟨b0, (L.scalar b0 a).obj xf⟩ : P.CoGrothendieck)) h_assoc) ≫
      (eqToHom (congrArg (fun a => (⟨b0, (L.scalar b0 a).obj xf⟩ : P.CoGrothendieck)) hm3) ≫
        (ι P b0).map ((L.scalarMul b0 a_rs a_t).hom.app xf)) ≫
      eqToHom (congrArg (fun a =>
        (⟨b0, (L.scalar b0 a).obj ((L.scalar b0 a_t).obj xf)⟩ : P.CoGrothendieck)) hmrs) ≫
      (ι P b0).map ((L.scalarMul b0 a_r a_s).hom.app ((L.scalar b0 a_t).obj xf)) := by
  subst hmin
  subst hmrs
  subst hm1
  subst hm3
  simp only [eqToHom_refl, Category.id_comp]
  have hcast_eq :
      eqToHom (congrArg (fun a => (⟨b0, (L.scalar b0 a).obj xf⟩ : P.CoGrothendieck)) h_assoc) =
        (ι P b0).map (eqToHom (congrArg (fun a => (L.scalar b0 a).obj xf) h_assoc)) := by
    have hp : ∀ {u v : O.obj.obj (op b0)} (e : u = v),
        eqToHom (congrArg (fun a => (⟨b0, (L.scalar b0 a).obj xf⟩ : P.CoGrothendieck)) e) =
          (ι P b0).map (eqToHom (congrArg (fun a => (L.scalar b0 a).obj xf) e)) := by
      intro u v e
      cases e
      simp only [eqToHom_refl]
      exact (CategoryTheory.Functor.map_id (ι P b0) _).symm
    exact hp h_assoc
  rw [hcast_eq, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
  refine congrArg (ι P b0).map ?_
  have hmul := L.mul_assoc b0 a_r a_s a_t xf
  rw [hmul, ← Category.assoc, eqToHom_trans]
  have htr : (congrArg (fun a => (L.scalar b0 a).obj xf) h_assoc).trans
      (congrArg (fun a => (L.scalar b0 a).obj xf) (_root_.mul_assoc a_r a_s a_t)) = rfl :=
    Subsingleton.elim _ _
  rw [htr, eqToHom_refl, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- A faithful functor into the total category of a linear Picard stack reflects the
associativity pentagon when each multiplication arrow satisfies the linear comparison
equation and the scalar comparisons are compatible with the associator cast. -/
theorem normalSmallPentagon_linearCancel
    {U : Type*} [Category* U] (n : U ⥤ P.CoGrothendieck) [n.Faithful]
    {u01 u02 u12 u34 u_end : U}
    (f0 : u01 ⟶ u02) (f1 : u01 ⟶ u12) (f2 : u12 ⟶ u_end)
    (f3 : u02 ⟶ u34) (f4 : u34 ⟶ u_end)
    {y0 y_t y_st y_s_t : P.CoGrothendieck} (ug : y_st ⟶ y_s_t)
    (a_r a_s a_t a_rs a_st a_rst1 a_rst2 : O.obj.obj (op y0.base))
    (b_r b_s b_rs : O.obj.obj (op y_t.base))
    (c_r : O.obj.obj (op y_st.base))
    (d_r : O.obj.obj (op y_s_t.base))
    (h_assoc : a_rst1 = a_rst2)
    (hm1 : a_rst1 = a_r * a_st)
    (hm3 : a_rst2 = a_rs * a_t)
    (hm4 : b_rs = b_r * b_s)
    (hmin : a_st = a_s * a_t)
    (hmrs : a_rs = a_r * a_s)
    (c_t : y_t ≅ S(y0, a_t))
    (c_st : y_st ≅ S(y0, a_st))
    (c_s_t : y_s_t ≅ S(y_t, b_s))
    (c_rst1 : n.obj u01 ⟶ S(y0, a_rst1))
    (c_rst2 : n.obj u02 ⟶ S(y0, a_rst2))
    (c_r_st : n.obj u12 ⟶ S(y_st, c_r))
    (c_rs_t : n.obj u34 ⟶ S(y_t, b_rs))
    (c_end : n.obj u_end ≅ S(y_s_t, d_r))
    (hRes1 : c_r = O.obj.map c_st.hom.base.op a_r)
    (hRes2 : c_r = O.obj.map ug.base.op d_r)
    (hRes3 : b_rs = O.obj.map c_t.hom.base.op a_rs)
    (hRes4 : d_r = O.obj.map c_s_t.hom.base.op b_r)
    (hResin : b_s = O.obj.map c_t.hom.base.op a_s)
    (hResrt : b_r = O.obj.map c_t.hom.base.op a_r)
    (hCast : n.map f0 ≫ c_rst2 =
      c_rst1 ≫ eqToHom (congrArg (fun a => S(y0, a)) h_assoc))
    (hE1 : c_rst1 ≫ eqToHom (congrArg (fun a => S(y0, a)) hm1) ≫
        (ι P y0.base).map ((L.scalarMul y0.base a_r a_st).hom.app y0.fiber) =
      n.map f1 ≫ c_r_st ≫ normalPicardScaledArrowFrom L c_st.hom a_r c_r hRes1)
    (hE2 : n.map f2 ≫ c_end.hom =
      c_r_st ≫ normalPicardScaledArrowFrom L ug d_r c_r hRes2)
    (hE3 : c_rst2 ≫ eqToHom (congrArg (fun a => S(y0, a)) hm3) ≫
        (ι P y0.base).map ((L.scalarMul y0.base a_rs a_t).hom.app y0.fiber) =
      n.map f3 ≫ c_rs_t ≫ normalPicardScaledArrowFrom L c_t.hom a_rs b_rs hRes3)
    (hE4 : c_rs_t ≫ eqToHom (congrArg (fun a => S(y_t, a)) hm4) ≫
        (ι P y_t.base).map ((L.scalarMul y_t.base b_r b_s).hom.app y_t.fiber) =
      n.map f4 ≫ c_end.hom ≫ normalPicardScaledArrowFrom L c_s_t.hom b_r d_r hRes4)
    (hEin : c_st.hom ≫ eqToHom (congrArg (fun a => S(y0, a)) hmin) ≫
        (ι P y0.base).map ((L.scalarMul y0.base a_s a_t).hom.app y0.fiber) =
      ug ≫ c_s_t.hom ≫ normalPicardScaledArrowFrom L c_t.hom a_s b_s hResin) :
    f1 ≫ f2 = f0 ≫ f3 ≫ f4 := by
  have scaledIso : ∀ {x y : P.CoGrothendieck} (e : x ≅ y)
      (s0 : O.obj.obj (op y.base)) (t0 : O.obj.obj (op x.base))
      (hov : t0 = O.obj.map e.hom.base.op s0),
      IsIso (normalPicardScaledArrowFrom L e.hom s0 t0 hov) := by
    intro x y e s0 t0 hov
    have back : s0 = O.obj.map e.inv.base.op t0 := by
      rw [hov, ← CommRingCat.comp_apply, ← Functor.map_comp]
      change s0 = O.obj.map (e.inv ≫ e.hom).base.op s0
      rw [Iso.inv_hom_id]
      change s0 = O.obj.map (𝟙 (op y.base)) s0
      rw [CategoryTheory.Functor.map_id]
      rfl
    have aux {p q : P.CoGrothendieck} (aa : p ⟶ q) (bb : q ⟶ p) (he : aa ≫ bb = 𝟙 p)
        (u0 : O.obj.obj (op p.base)) (v0 : O.obj.obj (op q.base))
        (ha' : u0 = O.obj.map aa.base.op v0) (hb' : v0 = O.obj.map bb.base.op u0) :
        normalPicardScaledArrowFrom L aa v0 u0 ha' ≫
          normalPicardScaledArrowFrom L bb u0 v0 hb' = 𝟙 _ := by
      have hi : u0 = O.obj.map (𝟙 p : p ⟶ p).base.op u0 := by
        change u0 = O.obj.map (𝟙 (op p.base)) u0
        rw [CategoryTheory.Functor.map_id]
        rfl
      have hab : u0 = O.obj.map (aa ≫ bb).base.op u0 := by rw [he]; exact hi
      refine (normalPicardScaledArrowFrom_comp L aa bb u0 v0 u0 hb' ha' hab).symm.trans ?_
      exact (show ∀ (k : p ⟶ p) (hk : u0 = O.obj.map k.base.op u0), k = 𝟙 p →
        normalPicardScaledArrowFrom L k u0 u0 hk = 𝟙 _ from
        fun k hk eq => by subst k; exact normalPicardScaledArrowFrom_id L _ _ hi) _ hab he
    exact ⟨normalPicardScaledArrowFrom L e.inv t0 s0 back,
      aux _ _ e.hom_inv_id t0 s0 hov back, aux _ _ e.inv_hom_id s0 t0 back hov⟩
  have scaledSquare : ∀ {x y z w : P.CoGrothendieck}
      (aa : x ⟶ y) (bb : y ⟶ w) (cc : x ⟶ z) (dd : z ⟶ w)
      (_ : aa ≫ bb = cc ≫ dd)
      (s0 : O.obj.obj (op x.base)) (t0 : O.obj.obj (op y.base))
      (u0 : O.obj.obj (op z.base)) (v0 : O.obj.obj (op w.base))
      (ha' : s0 = O.obj.map aa.base.op t0) (hb' : t0 = O.obj.map bb.base.op v0)
      (hc' : s0 = O.obj.map cc.base.op u0) (hd' : u0 = O.obj.map dd.base.op v0),
      normalPicardScaledArrowFrom L aa t0 s0 ha' ≫
          normalPicardScaledArrowFrom L bb v0 t0 hb' =
        normalPicardScaledArrowFrom L cc u0 s0 hc' ≫
          normalPicardScaledArrowFrom L dd v0 u0 hd' := by
    intro x y z w aa bb cc dd eq s0 t0 u0 v0 ha' hb' hc' hd'
    have hcomp : s0 = O.obj.map (aa ≫ bb).base.op v0 := by
      change s0 = O.obj.map (bb.base.op ≫ aa.base.op) v0
      rw [Functor.map_comp, CommRingCat.comp_apply, ← hb', ← ha']
    refine (normalPicardScaledArrowFrom_comp L aa bb v0 t0 s0 hb' ha' hcomp).symm.trans ?_
    suffices ∀ (k : x ⟶ w) (hk : s0 = O.obj.map k.base.op v0), k = cc ≫ dd →
        normalPicardScaledArrowFrom L k v0 s0 hk =
          normalPicardScaledArrowFrom L cc u0 s0 hc' ≫
            normalPicardScaledArrowFrom L dd v0 u0 hd' from this _ hcomp eq
    intro k hk he
    subst k
    exact normalPicardScaledArrowFrom_comp L cc dd v0 u0 s0 hd' hc' hk
  have scaledCongr : ∀ {x y : P.CoGrothendieck} (f : x ⟶ y)
      (s0 s0' : O.obj.obj (op y.base)) (r0 r0' : O.obj.obj (op x.base))
      (hs : s0 = s0') (hr : r0 = r0')
      (hov : r0 = O.obj.map f.base.op s0) (hov' : r0' = O.obj.map f.base.op s0'),
      eqToHom (congrArg (fun a => S(x, a)) hr) ≫
        normalPicardScaledArrowFrom L f s0' r0' hov' =
      normalPicardScaledArrowFrom L f s0 r0 hov ≫
        eqToHom (congrArg (fun a => S(y, a)) hs) := by
    intro x y f s0 s0' r0 r0' hs hr hov hov'
    subst s0'
    subst r0'
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have scaled_eqToHom_ι : ∀ (b0 : D) (xf : P.obj ⟨op b0⟩)
      {p q : O.obj.obj (op b0)} (e : p = q),
      eqToHom (congrArg (fun a => (⟨b0, (L.scalar b0 a).obj xf⟩ : P.CoGrothendieck)) e) =
        (ι P b0).map (eqToHom (congrArg (fun a => (L.scalar b0 a).obj xf) e)) := by
    intro b0 xf p q e
    cases e
    simp only [eqToHom_refl]
    exact (CategoryTheory.Functor.map_id (ι P b0) _).symm
  let A1 := normalPicardScaledArrowFrom L c_st.hom a_r c_r hRes1
  let A2 := normalPicardScaledArrowFrom L ug d_r c_r hRes2
  let A3 := normalPicardScaledArrowFrom L c_t.hom a_rs b_rs hRes3
  let A4 := normalPicardScaledArrowFrom L c_s_t.hom b_r d_r hRes4
  let Ain := normalPicardScaledArrowFrom L c_t.hom a_s b_s hResin
  obtain ⟨hm_mul, hResrtAin, hmulEq⟩ :=
    normalPicardScaledArrowFrom_mul L c_t.hom a_r a_s b_r b_s hResrt hResin
  let Bin := normalPicardScaledArrowFrom L Ain a_r b_r hResrtAin
  let mul1 := eqToHom (congrArg (fun a => S(y0, a)) hm1) ≫
    (ι P y0.base).map ((L.scalarMul y0.base a_r a_st).hom.app y0.fiber)
  let mul3 := eqToHom (congrArg (fun a => S(y0, a)) hm3) ≫
    (ι P y0.base).map ((L.scalarMul y0.base a_rs a_t).hom.app y0.fiber)
  let mul4 := eqToHom (congrArg (fun a => S(y_t, a)) hm4) ≫
    (ι P y_t.base).map ((L.scalarMul y_t.base b_r b_s).hom.app y_t.fiber)
  let mulin_fib := eqToHom (congrArg (fun a => (L.scalar y0.base a).obj y0.fiber) hmin) ≫
    (L.scalarMul y0.base a_s a_t).hom.app y0.fiber
  have hmulin_eq :
      eqToHom (congrArg (fun a => S(y0, a)) hmin) ≫
        (ι P y0.base).map ((L.scalarMul y0.base a_s a_t).hom.app y0.fiber) =
      (ι P y0.base).map mulin_fib := by
    rw [scaled_eqToHom_ι y0.base y0.fiber hmin, ← Functor.map_comp]
  have hEin_ι : c_st.hom ≫ (ι P y0.base).map mulin_fib = ug ≫ c_s_t.hom ≫ Ain := by
    rw [← hmulin_eq]
    exact hEin
  have hOver_id : a_r = O.obj.map (𝟙 y0.base).op a_r :=
    (O.obj.map_id_apply (op y0.base) a_r).symm
  have hComb2 : d_r = O.obj.map (c_s_t.hom ≫ Ain).base.op a_r := by
    change d_r = O.obj.map (Ain.base.op ≫ c_s_t.hom.base.op) a_r
    rw [Functor.map_comp, CommRingCat.comp_apply, ← hResrtAin, ← hRes4]
  have hscaledEin :
      A2 ≫ A4 ≫ Bin = A1 ≫ (ι P y0.base).map ((L.scalar y0.base a_r).map mulin_fib) := by
    have hsq := scaledSquare c_st.hom ((ι P y0.base).map mulin_fib) ug (c_s_t.hom ≫ Ain)
      hEin_ι c_r a_r d_r a_r hRes1 hOver_id hRes2 hComb2
    have hR2 : normalPicardScaledArrowFrom L (c_s_t.hom ≫ Ain) a_r d_r hComb2 = A4 ≫ Bin :=
      normalPicardScaledArrowFrom_comp L c_s_t.hom Ain a_r b_r d_r hResrtAin hRes4 hComb2
    have hvert : normalPicardScaledArrowFrom L ((ι P y0.base).map mulin_fib) a_r a_r hOver_id =
        (ι P y0.base).map ((L.scalar y0.base a_r).map mulin_fib) :=
      normalSmallPentagon_scaledVertical L mulin_fib a_r hOver_id
    rw [hR2, hvert] at hsq
    exact hsq.symm
  let tgtCast := eqToHom (congrArg (fun a => S(S(y0, a_t), a)) hmrs)
  let IPyMul := (ι P y0.base).map
    ((L.scalarMul y0.base a_r a_s).hom.app ((L.scalar y0.base a_t).obj y0.fiber))
  have hmulC : A3 ≫ tgtCast ≫ IPyMul = mul4 ≫ Bin := by
    have hsc := scaledCongr c_t.hom a_rs (a_r * a_s) b_rs (b_r * b_s)
      hmrs hm4 hRes3 hm_mul
    rw [← Category.assoc, ← hsc, Category.assoc, hmulEq, ← Category.assoc]
  have hTailGoal :
      mul1 ≫ (ι P y0.base).map ((L.scalar y0.base a_r).map mulin_fib) =
        eqToHom (congrArg (fun a => S(y0, a)) h_assoc) ≫ (mul3 ≫ tgtCast ≫ IPyMul) :=
    normalSmallPentagon_fibreTail L y0.base y0.fiber
      a_r a_s a_t a_rs a_st a_rst1 a_rst2 h_assoc hm1 hm3 hmin hmrs
  have hL : (n.map f1 ≫ n.map f2) ≫ (c_end.hom ≫ A4 ≫ Bin) =
      c_rst1 ≫ mul1 ≫ (ι P y0.base).map ((L.scalar y0.base a_r).map mulin_fib) := by
    rw [Category.assoc, ← Category.assoc (n.map f2) c_end.hom (A4 ≫ Bin), hE2,
      Category.assoc c_r_st A2 (A4 ≫ Bin), hscaledEin,
      ← Category.assoc c_r_st A1 _, ← Category.assoc (n.map f1) (c_r_st ≫ A1) _,
      ← hE1, Category.assoc]
  have hR : (n.map f0 ≫ n.map f3 ≫ n.map f4) ≫ (c_end.hom ≫ A4 ≫ Bin) =
      n.map f0 ≫ c_rst2 ≫ mul3 ≫ tgtCast ≫ IPyMul := by
    rw [Category.assoc, Category.assoc (n.map f3) (n.map f4) (c_end.hom ≫ A4 ≫ Bin),
      ← Category.assoc c_end.hom A4 Bin, ← Category.assoc (n.map f4) (c_end.hom ≫ A4) Bin,
      ← hE4, Category.assoc c_rs_t mul4 Bin, ← hmulC,
      ← Category.assoc c_rs_t A3 (tgtCast ≫ IPyMul),
      ← Category.assoc (n.map f3) (c_rs_t ≫ A3) (tgtCast ≫ IPyMul),
      ← hE3, Category.assoc c_rst2 mul3 (tgtCast ≫ IPyMul)]
  have hpost : (n.map f1 ≫ n.map f2) ≫ (c_end.hom ≫ A4 ≫ Bin) =
      (n.map f0 ≫ n.map f3 ≫ n.map f4) ≫ (c_end.hom ≫ A4 ≫ Bin) := by
    rw [hL, hR, ← Category.assoc (n.map f0) c_rst2 (mul3 ≫ tgtCast ≫ IPyMul),
      hCast, Category.assoc c_rst1 _ (mul3 ≫ tgtCast ≫ IPyMul), ← hTailGoal]
  have : IsIso A4 := scaledIso c_s_t b_r d_r hRes4
  have : IsIso Ain := scaledIso c_t a_s b_s hResin
  have : IsIso Bin := scaledIso (asIso Ain) a_r b_r hResrtAin
  have : IsIso (c_end.hom ≫ A4 ≫ Bin) := inferInstance
  apply n.map_injective
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  exact (cancel_mono (c_end.hom ≫ A4 ≫ Bin)).mp hpost

end HodgeAtoms.Stack
