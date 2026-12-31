module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_one

public noncomputable section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Scaling a vertical arrow along the fibre inclusion of a linear Picard stack is the fibre inclusion of the scaled fibre arrow. -/
theorem normalPicardScaledArrowFrom_ι_map
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    {b : D} {X Y : P.obj ⟨op b⟩} (φ : X ⟶ Y)
    (s : O.obj.obj (op b))
    (h : s = O.obj.map (𝟙 b).op s) :
    normalPicardScaledArrowFrom L ((ι P b).map φ) s s h =
      (ι P b).map ((L.scalar b s).map φ) := by
  rw [normalPicardScaledArrowFrom_eq]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
  simp only [eqToHom_refl, Category.comp_id]
  dsimp only [Pseudofunctor.CoGrothendieck.ι]
  rw [CategoryTheory.Functor.map_comp]
  have hmiddle :
      (L.scalar b s).map ((P.mapId ⟨op b⟩).inv.toNatTrans.app Y) ≫
          eqToHom (congrArg (fun a => (L.scalar b a).obj
            ((P.map (𝟙 b).op.toLoc).toFunctor.obj Y)) h) ≫
          (L.scalarRestriction (𝟙 b) s).inv.app Y =
        (P.mapId ⟨op b⟩).inv.toNatTrans.app ((L.scalar b s).obj Y) := by
    have hh : h = (O.obj.map_id_apply (op b) s).symm := Subsingleton.elim _ _
    subst hh
    let e0 := O.obj.map_id_apply (op b) s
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
    have hE : E0 ≫ Eh = 𝟙 _ := by
      dsimp [E0, Eh]
      rw [CategoryTheory.eqToHom_trans, CategoryTheory.eqToHom_refl]
    have hSS : Shom ≫ Sinv = 𝟙 _ := by
      dsimp [Shom, Sinv]
      rw [← CategoryTheory.Functor.map_comp]
      have hmap : (P.mapId ⟨op b⟩).hom.toNatTrans.app Y ≫
          (P.mapId ⟨op b⟩).inv.toNatTrans.app Y = 𝟙 _ := by simp
      rw [hmap, CategoryTheory.Functor.map_id]
    have hRR : Rhom ≫ Rinv = 𝟙 _ := by dsimp [Rhom, Rinv]; simp
    have hMinv : Minv ≫ Mhom = 𝟙 _ := by simp [Mhom, Minv]
    have hcomp : Mhom ≫ (Sinv ≫ Eh ≫ Rinv) = 𝟙 _ := by
      rw [← hrid]
      simp only [Category.assoc]
      rw [← Category.assoc Shom Sinv (Eh ≫ Rinv), hSS, Category.id_comp,
        ← Category.assoc E0 Eh Rinv, hE, Category.id_comp, hRR]
      rfl
    calc Sinv ≫ Eh ≫ Rinv
        = (Minv ≫ Mhom) ≫ (Sinv ≫ Eh ≫ Rinv) := by rw [hMinv, Category.id_comp]
      _ = Minv ≫ (Mhom ≫ (Sinv ≫ Eh ≫ Rinv)) := by rw [Category.assoc]
      _ = Minv := by rw [hcomp, Category.comp_id]
  simp only [Category.assoc]
  rw [hmiddle]

set_option backward.isDefEq.respectTransparency false in
/-- Abstract linear-Picard model cancellation for the outer unit triangle. -/
theorem normalPicard_outerUnitTriangle_model
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    {y ys y1s y1_s : P.CoGrothendieck}
    (r1 rs r1s : O.obj.obj (op y.base))
    (rs1 : O.obj.obj (op ys.base))
    (h1 : r1 = 1) (h1s : rs1 = 1) (hm : r1s = r1 * rs) (heq : r1s = rs)
    (a_img : y1s ⟶ y1_s) (uinv : y1_s ⟶ ys) (n_eq : y1s ⟶ ys)
    (cs : ys ⟶ ⟨y.base, (L.scalar y.base rs).obj y.fiber⟩) [IsIso cs]
    (c1s : y1s ⟶ ⟨y.base, (L.scalar y.base r1s).obj y.fiber⟩)
    (cs1 : y1_s ⟶ ⟨ys.base, (L.scalar ys.base rs1).obj ys.fiber⟩)
    (hRes : rs1 = O.obj.map cs.base.op r1)
    (hUinv : uinv = cs1 ≫
      eqToHom (congrArg (fun a => (⟨ys.base, (L.scalar ys.base a).obj ys.fiber⟩ : P.CoGrothendieck)) h1s) ≫
      (ι P ys.base).map ((L.scalarOne ys.base).hom.app ys.fiber))
    (hA : c1s ≫
      eqToHom (congrArg (fun a => (⟨y.base, (L.scalar y.base a).obj y.fiber⟩ : P.CoGrothendieck)) hm) ≫
      (ι P y.base).map ((L.scalarMul y.base r1 rs).hom.app y.fiber) =
      a_img ≫ cs1 ≫ normalPicardScaledArrowFrom L cs r1 rs1 hRes)
    (hC : n_eq ≫ cs = c1s ≫
      eqToHom (congrArg (fun a => (⟨y.base, (L.scalar y.base a).obj y.fiber⟩ : P.CoGrothendieck)) heq)) :
    a_img ≫ uinv = n_eq := by
  subst h1 h1s hm
  simp only [eqToHom_refl, Category.id_comp] at hUinv hA
  subst hUinv
  have hOneHom :
      (ι P ys.base).map ((L.scalarOne ys.base).hom.app ys.fiber) ≫ cs =
        normalPicardScaledArrowFrom L cs 1 1 hRes ≫
          (ι P y.base).map ((L.scalarOne y.base).hom.app ((L.scalar y.base rs).obj y.fiber)) := by
    let target : P.CoGrothendieck := ⟨y.base, (L.scalar y.base rs).obj y.fiber⟩
    have h1 := normalPicardScaledArrowFrom_one L (x := ys) (y := target) cs
    have hL : (ι P ys.base).map ((L.scalarOne ys.base).hom.app ys.fiber) ≫
        (ι P ys.base).map ((L.scalarOne ys.base).inv.app ys.fiber) = 𝟙 _ := by
      rw [← Functor.map_comp]
      change (ι P ys.base).map ((L.scalarOne ys.base).hom.app ys.fiber ≫
        (L.scalarOne ys.base).inv.app ys.fiber) = 𝟙 _
      simp
    have hR : (ι P y.base).map ((L.scalarOne y.base).inv.app target.fiber) ≫
        (ι P y.base).map ((L.scalarOne y.base).hom.app target.fiber) = 𝟙 target := by
      rw [← Functor.map_comp]
      change (ι P y.base).map ((L.scalarOne y.base).inv.app target.fiber ≫
        (L.scalarOne y.base).hom.app target.fiber) = 𝟙 target
      simp
      rfl
    have hh : (map_one (O.obj.map cs.base.op).hom).symm = hRes := Subsingleton.elim _ _
    rw [hh] at h1
    calc (ι P ys.base).map ((L.scalarOne ys.base).hom.app ys.fiber) ≫ cs
        = (ι P ys.base).map ((L.scalarOne ys.base).hom.app ys.fiber) ≫
            (cs ≫ (ι P y.base).map ((L.scalarOne y.base).inv.app target.fiber)) ≫
            (ι P y.base).map ((L.scalarOne y.base).hom.app target.fiber) := by
          rw [Category.assoc cs, hR, Category.comp_id]
      _ = ((ι P ys.base).map ((L.scalarOne ys.base).hom.app ys.fiber) ≫
            (ι P ys.base).map ((L.scalarOne ys.base).inv.app ys.fiber)) ≫
            normalPicardScaledArrowFrom L cs 1 1 hRes ≫
            (ι P y.base).map ((L.scalarOne y.base).hom.app target.fiber) := by
          rw [h1]; simp only [Category.assoc]
      _ = normalPicardScaledArrowFrom L cs 1 1 hRes ≫
            (ι P y.base).map ((L.scalarOne y.base).hom.app target.fiber) := by
          rw [hL, Category.id_comp]
  have hcast : ∀ {a a' : O.obj.obj (op y.base)} (e : a = a'),
      (ι P y.base).map (eqToHom (congrArg (fun c => (L.scalar y.base c).obj y.fiber) e)) =
        eqToHom (congrArg (fun c => (⟨y.base, (L.scalar y.base c).obj y.fiber⟩ : P.CoGrothendieck)) e) := by
    intro a a' e
    cases e
    simp only [eqToHom_refl]
    change (ι P y.base).map (𝟙 ((L.scalar y.base a).obj y.fiber)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
  apply (cancel_mono cs).mp
  rw [hC]
  calc (a_img ≫ cs1 ≫ (ι P ys.base).map ((L.scalarOne ys.base).hom.app ys.fiber)) ≫ cs
      = a_img ≫ cs1 ≫ ((ι P ys.base).map ((L.scalarOne ys.base).hom.app ys.fiber) ≫ cs) := by
        simp only [Category.assoc]
    _ = (a_img ≫ cs1 ≫ normalPicardScaledArrowFrom L cs 1 1 hRes) ≫
          (ι P y.base).map ((L.scalarOne y.base).hom.app ((L.scalar y.base rs).obj y.fiber)) := by
        rw [hOneHom]; simp only [Category.assoc]
    _ = c1s ≫ (ι P y.base).map ((L.scalarMul y.base 1 rs).hom.app y.fiber) ≫
          (ι P y.base).map ((L.scalarOne y.base).hom.app ((L.scalar y.base rs).obj y.fiber)) := by
        rw [← hA, Category.assoc]
    _ = c1s ≫ (ι P y.base).map
          ((L.scalarMul y.base 1 rs).hom.app y.fiber ≫
            (L.scalarOne y.base).hom.app ((L.scalar y.base rs).obj y.fiber)) := by
        rw [← Functor.map_comp]
    _ = c1s ≫ eqToHom (congrArg (fun a => (⟨y.base, (L.scalar y.base a).obj y.fiber⟩ : P.CoGrothendieck)) heq) := by
        rw [L.one_mul y.base rs y.fiber, hcast (_root_.one_mul rs)]

set_option backward.isDefEq.respectTransparency false in
/-- Abstract linear-Picard model cancellation for the inner unit triangle. -/
theorem normalPicard_innerUnitTriangle_model
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    {y y1 ys ys1 ys_1 : P.CoGrothendieck}
    (rs r1 rs1 : O.obj.obj (op y.base))
    (r1s : O.obj.obj (op y1.base))
    (h1 : r1 = 1) (hm : rs1 = rs * r1) (heq : rs1 = rs)
    (uinv : y1 ⟶ y)
    (a_img : ys1 ⟶ ys_1) (As_uinv : ys_1 ⟶ ys) (n_eq : ys1 ⟶ ys)
    (cs : ys ⟶ ⟨y.base, (L.scalar y.base rs).obj y.fiber⟩) [IsIso cs]
    (c1 : y1 ⟶ ⟨y.base, (L.scalar y.base r1).obj y.fiber⟩)
    (c_s1 : ys1 ⟶ ⟨y.base, (L.scalar y.base rs1).obj y.fiber⟩)
    (c1s : ys_1 ⟶ ⟨y1.base, (L.scalar y1.base r1s).obj y1.fiber⟩)
    (hRes_mul : r1s = O.obj.map c1.base.op rs)
    (hRes_u : r1s = O.obj.map uinv.base.op rs)
    (hUinv : uinv = c1 ≫
      eqToHom (congrArg (fun a => (⟨y.base, (L.scalar y.base a).obj y.fiber⟩ : P.CoGrothendieck)) h1) ≫
      (ι P y.base).map ((L.scalarOne y.base).hom.app y.fiber))
    (hA : c_s1 ≫
      eqToHom (congrArg (fun a => (⟨y.base, (L.scalar y.base a).obj y.fiber⟩ : P.CoGrothendieck)) hm) ≫
      (ι P y.base).map ((L.scalarMul y.base rs r1).hom.app y.fiber) =
      a_img ≫ c1s ≫ normalPicardScaledArrowFrom L c1 rs r1s hRes_mul)
    (hNat : As_uinv ≫ cs = c1s ≫ normalPicardScaledArrowFrom L uinv rs r1s hRes_u)
    (hC : n_eq ≫ cs = c_s1 ≫
      eqToHom (congrArg (fun a => (⟨y.base, (L.scalar y.base a).obj y.fiber⟩ : P.CoGrothendieck)) heq)) :
    a_img ≫ As_uinv = n_eq := by
  subst h1 hm
  simp only [eqToHom_refl, Category.id_comp] at hUinv hA
  subst hUinv
  have hid : rs = O.obj.map ((ι P y.base).map ((L.scalarOne y.base).hom.app y.fiber)).base.op rs :=
    (O.obj.map_id_apply (op y.base) rs).symm
  have hcomp :
      normalPicardScaledArrowFrom L
        (c1 ≫ (ι P y.base).map ((L.scalarOne y.base).hom.app y.fiber)) rs r1s hRes_u =
        normalPicardScaledArrowFrom L c1 rs r1s hRes_mul ≫
          (ι P y.base).map ((L.scalar y.base rs).map ((L.scalarOne y.base).hom.app y.fiber)) := by
    rw [normalPicardScaledArrowFrom_comp L c1
        ((ι P y.base).map ((L.scalarOne y.base).hom.app y.fiber))
        rs rs r1s hid hRes_mul hRes_u]
    rw [normalPicardScaledArrowFrom_ι_map L ((L.scalarOne y.base).hom.app y.fiber) rs hid]
  have hcast : ∀ {a a' : O.obj.obj (op y.base)} (e : a = a'),
      (ι P y.base).map (eqToHom (congrArg (fun c => (L.scalar y.base c).obj y.fiber) e)) =
        eqToHom (congrArg (fun c => (⟨y.base, (L.scalar y.base c).obj y.fiber⟩ : P.CoGrothendieck)) e) := by
    intro a a' e
    cases e
    simp only [eqToHom_refl]
    change (ι P y.base).map (𝟙 ((L.scalar y.base a).obj y.fiber)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id]
  apply (cancel_mono cs).mp
  rw [hC]
  calc (a_img ≫ As_uinv) ≫ cs
      = a_img ≫ (As_uinv ≫ cs) := by rw [Category.assoc]
    _ = a_img ≫ c1s ≫
          normalPicardScaledArrowFrom L
            (c1 ≫ (ι P y.base).map ((L.scalarOne y.base).hom.app y.fiber)) rs r1s hRes_u := by
        rw [hNat]
    _ = (a_img ≫ c1s ≫ normalPicardScaledArrowFrom L c1 rs r1s hRes_mul) ≫
          (ι P y.base).map ((L.scalar y.base rs).map ((L.scalarOne y.base).hom.app y.fiber)) := by
        rw [hcomp]; simp only [Category.assoc]
    _ = c_s1 ≫ (ι P y.base).map ((L.scalarMul y.base rs 1).hom.app y.fiber) ≫
          (ι P y.base).map ((L.scalar y.base rs).map ((L.scalarOne y.base).hom.app y.fiber)) := by
        rw [← hA, Category.assoc]
    _ = c_s1 ≫ (ι P y.base).map
          ((L.scalarMul y.base rs 1).hom.app y.fiber ≫
            (L.scalar y.base rs).map ((L.scalarOne y.base).hom.app y.fiber)) := by
        rw [← Functor.map_comp]
    _ = c_s1 ≫ eqToHom (congrArg (fun a => (⟨y.base, (L.scalar y.base a).obj y.fiber⟩ : P.CoGrothendieck)) heq) := by
        rw [L.mul_one y.base rs y.fiber, hcast (_root_.mul_one rs)]

end HodgeAtoms.Stack
