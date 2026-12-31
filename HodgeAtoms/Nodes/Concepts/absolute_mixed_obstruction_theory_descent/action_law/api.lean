module

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.route_point.api
import all HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.route_point.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.rigid_comparison

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A normalized comparison on the atlas satisfies the action law if its projection
does and the projection from the action triple is rigid on the units. -/
theorem mixedAtlasLift {S : Scheme.{0}} {G : Over S} [GrpObj G] {M : StackOver S}
    (act : DmStackGroupAction (G := G) M.X M.toBase)
    {Q D : StackInGroupoids.{0}} (A : StackInGroupoids.Hom M.X Q)
    {q : StackInGroupoids.Hom Q D} {n : StackInGroupoids.Hom (schemeStack S) D}
    {β : (A ≫ q : M.X.toSchPseudofunctor ⟶ D.toSchPseudofunctor) ≅ M.toBase ≫ n} :
    let proj := groupSchemeActionProjectionPseudofunctor G M
    ∀ (c : (act.smul ≫ A : (groupSchemeActionProduct G M).X.toSchPseudofunctor ⟶
        Q.toSchPseudofunctor) ≅ proj ≫ A),
    IsTwoCartesianWithCell (F := Q) (X := D) (F' := M.X) (X' := schemeStack S) q n A M.toBase β →
    (∀ V, (A.app V).toFunctor.Faithful) →
    (∀ V x, ∃ h, cellAt c.hom V ((act.unitMap.app V).toFunctor.obj x) = eqToHom h) →
    (let p := TauCeti.Stack.twoFiberProduct.snd.{1,0} (gSqToS (G := G)) M.toBase
    ∀ (σ : (p : (tripDom (G := G) M.toBase).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor) ≅ p),
    (∀
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : (tripDom (G := G) M.toBase).toSchPseudofunctor.obj V),
    let u := ((M.toBase.app V).toFunctor.obj y.snd).down.as ≫ (η[G]).left
    y.fst.fst.down.as = u → y.fst.snd.down.as = u → cellAt σ.hom V y = 𝟙 _) →
    ∀ V y, cellAt σ.hom V y = 𝟙 _) →
    (∀
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : (tripDom (G := G) M.toBase).toSchPseudofunctor.obj V),
    let u := ((M.toBase.app V).toFunctor.obj y.snd).down.as ≫ (η[G]).left
    y.fst.fst.down.as = u → y.fst.snd.down.as = u →
    (act.mulWhisker.app V).toFunctor.obj y = (act.unitMap.app V).toFunctor.obj y.snd ∧
    ((act.assoc.vcomp act.actWhisker).app V).toFunctor.obj y = (act.unitMap.app V).toFunctor.obj y.snd ∧
    (act.faceDrop.app V).toFunctor.obj y = (act.unitMap.app V).toFunctor.obj y.snd) →
    (∀ (W : LocallyDiscrete Scheme.{0}ᵒᵖ) (y : (tripDom (G := G) M.toBase).toSchPseudofunctor.obj W),
    let m := (act.mulWhisker.app W).toFunctor.obj y
    let t := ((act.assoc.vcomp act.actWhisker).app W).toFunctor.obj y
    let r := (act.faceDrop.app W).toFunctor.obj y
    let s := (act.smul.app W).toFunctor
    let P := (proj.app W).toFunctor
    let B := (A.app W).toFunctor
    let H := (q.app W).toFunctor
    ∀ (hx : s.obj t = s.obj m) (hy : P.obj t = s.obj r) (hz : P.obj r = P.obj m),
    H.map (cellAt c.hom W t ≫ B.map (eqToHom hy) ≫ cellAt c.hom W r) =
      H.map (B.map (eqToHom hx) ≫ cellAt c.hom W m ≫ B.map (eqToHom hz.symm))) →
    ActionAtlasMultiplicative (X := M) act A c := by
  intro proj c cart faithful unit rigid faces projected
  let K := (tripDom (G := G) M.toBase).toSchPseudofunctor
  let r := act.faceDrop
  let m := act.mulWhisker
  let t := act.assoc.vcomp act.actWhisker
  let edge (u : StackInGroupoids.Hom (tripDom (G := G) M.toBase) (groupSchemeActionProduct G M).X) :=
    Bicategory.associator (B := SchPseudofunctor.{0}) u act.smul A ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) u c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) u proj A).symm
  let d :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := K) (G := M.X.toSchPseudofunctor)) _ _ (act.mulWhisker_snd.trans act.faceDrop_snd.symm)
  let e :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := K) (G := M.X.toSchPseudofunctor)) _ _ (equivariantLinearization_hbq S G act)
  let g :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := K) (G := M.X.toSchPseudofunctor)) _ _ act.mul_smul
  let a := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) g.symm A ≪≫ edge m ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) d A
  let b := edge t ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) e A ≪≫ edge r
  let P := fun V (y : (tripDom (G := G) M.toBase).toSchPseudofunctor.obj V) =>
    let u := ((M.toBase.app V).toFunctor.obj y.snd).down.as ≫ (η[G]).left
    y.fst.fst.down.as = u ∧ y.fst.snd.down.as = u
  have eqcell {u w : K ⟶ M.X.toSchPseudofunctor} (h : u = w) V (y : K.obj V) :
      cellAt (eqToIso h).hom V y = eqToHom (congrArg (fun f => (f.app V).toFunctor.obj y) h) ∧
      cellAt (eqToIso h).inv V y = eqToHom (congrArg (fun f => (f.app V).toFunctor.obj y) h.symm) := by
    subst w
    exact ⟨rfl,rfl⟩
  have ha V (y : K.obj V) :
      let F := (A.app V).toFunctor
      cellAt a.hom V y = F.map (cellAt g.inv V y) ≫ cellAt c.hom V ((m.app V).toFunctor.obj y) ≫
        F.map (cellAt d.hom V y) := by
    intro F
    change F.map (cellAt g.inv V y) ≫ (𝟙 _ ≫ cellAt c.hom V ((m.app V).toFunctor.obj y) ≫ 𝟙 _) ≫
      F.map (cellAt d.hom V y) = _
    rw [Category.id_comp, Category.comp_id]
  have hb V (y : K.obj V) :
      let F := (A.app V).toFunctor
      cellAt b.hom V y = cellAt c.hom V ((t.app V).toFunctor.obj y) ≫ F.map (cellAt e.hom V y) ≫
        cellAt c.hom V ((r.app V).toFunctor.obj y) := by
    intro F
    change (𝟙 _ ≫ cellAt c.hom V ((t.app V).toFunctor.obj y) ≫ 𝟙 _) ≫ F.map (cellAt e.hom V y) ≫
      𝟙 _ ≫ cellAt c.hom V ((r.app V).toFunctor.obj y) ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have H := mixedAtlasRigidComparison cart (v := r.vcomp proj) a b P faithful (by
    dsimp only [r,proj]
    rw [act.faceDrop_snd]
    exact fun σ h => rigid σ (fun V y hf hg => h V y ⟨hf,hg⟩)) (by
    intro V y
    rw [ha, hb]
    dsimp only [g,e,d]
    rw [(eqcell act.mul_smul V y).2, (eqcell (equivariantLinearization_hbq S G act) V y).1,
      (eqcell (act.mulWhisker_snd.trans act.faceDrop_snd.symm) V y).1]
    exact (projected V y (congrArg (fun f => (f.app V).toFunctor.obj y) act.mul_smul.symm)
      (congrArg (fun f => (f.app V).toFunctor.obj y) (equivariantLinearization_hbq S G act))
      (congrArg (fun f => (f.app V).toFunctor.obj y)
        (act.faceDrop_snd.trans act.mulWhisker_snd.symm))).symm) (by
    intro V y hy
    obtain ⟨hm, ht, hr⟩ := faces V y hy.1 hy.2
    have norm (w : (groupSchemeActionProduct G M).X.toSchPseudofunctor.obj V)
        (hw : w = (act.unitMap.app V).toFunctor.obj y.snd) :
        ∃ h, cellAt c.hom V w = eqToHom h := by subst w; exact unit V _
    obtain ⟨_,em⟩ := norm _ hm
    obtain ⟨_,et⟩ := norm _ ht
    obtain ⟨_,er⟩ := norm _ hr
    rw [ha, hb]
    dsimp only [g,e,d,m,t,r]
    rw [em, et, er, (eqcell act.mul_smul V y).2, (eqcell (equivariantLinearization_hbq S G act) V y).1,
      (eqcell (act.mulWhisker_snd.trans act.faceDrop_snd.symm) V y).1]
    simp only [eqToHom_map, eqToHom_trans])
  intro V y F α d' e' g'
  have hinv {u w : K ⟶ M.X.toSchPseudofunctor} (l : u ≅ w) :
      inv (F.map (cellAt l.hom V y)) = F.map (cellAt l.inv V y) := by
    apply IsIso.inv_eq_of_hom_inv_id
    rw [← CategoryTheory.Functor.map_comp]
    exact (congrArg F.map (show cellAt l.hom V y ≫ cellAt l.inv V y = 𝟙 _ from
      congrArg (fun p => (p.as.app V).toNatTrans.app y) l.hom_inv_id)).trans (F.map_id _)
  have h := H V y
  rw [ha, hb] at h
  rw [hinv, hinv]
  have hd : F.map (cellAt d.hom V y) ≫ F.map (cellAt d.inv V y) = 𝟙 _ := by
    rw [← hinv d, IsIso.hom_inv_id]
  have hh := congrArg (· ≫ F.map (cellAt d.inv V y)) h
  dsimp only [F] at hd hh
  simp only [Category.assoc, hd] at hh
  erw [Category.comp_id] at hh
  exact hh

end HodgeAtoms
