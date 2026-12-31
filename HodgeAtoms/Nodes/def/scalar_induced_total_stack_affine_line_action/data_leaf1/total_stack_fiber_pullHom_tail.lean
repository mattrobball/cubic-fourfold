module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack

public section

open CategoryTheory Opposite Pseudofunctor
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc v u

set_option backward.isDefEq.respectTransparency false in
/-- Per-index collapse of the pullback of the local fibre morphism: postcomposing the
pullback of `s f` along `hf` with the canonical comparison isomorphism for the common
arrow `h` gives the head comparison isomorphism, followed by the pullback of the fibre
component of `φ_f`, followed by the tail transports through the composite pullback
arrows to the common target over the domain of the cartesian lift of `q.base` at
`E'.base`. -/
@[blueprint "total_stack_fiber_pullHom_tail"]
theorem total_stack_fiber_pullHom_tail {C : Type uc} [Category.{vc, uc} C]
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    {S : C} (R : Sieve S)
    (E E' : (totalStack P).obj ⟨op S⟩)
    (φ : ((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E ⟶
      ((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E')
    (a : E.base ⟶ E'.base)
    (ha : ∀ f : R.arrows.category,
      (X.map f.obj.hom.op.toLoc).toFunctor.map a = (φ.hom f).base)
    (Yc : X.CoGrothendieck) (q : Yc ⟶ ⟨S, E.base⟩)
    (T : ∀ f : R.arrows.category,
        (P.map ((ι X f.obj.left).map (φ.hom f).base).op.toLoc).toFunctor.obj
            ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber)
          ⟶
          (P.map ((ι X f.obj.left).map
            ((X.map f.obj.hom.op.toLoc).toFunctor.map a)).op.toLoc).toFunctor.obj
            ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber))
    (hT : ∀ f : R.arrows.category, T f = pbEq (P := P)
        (congrArg (fun u => (ι X f.obj.left).map u) (ha f).symm)
        ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber))
    (I : ∀ f : R.arrows.category,
        (P.map (cartesianLift (F := X) E.base f.obj.hom).op.toLoc).toFunctor.obj
            ((P.map ((ι X S).map a).op.toLoc).toFunctor.obj E'.fiber) ≅
          (P.map ((ι X f.obj.left).map
            ((X.map f.obj.hom.op.toLoc).toFunctor.map a)).op.toLoc).toFunctor.obj
            ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber))
    (hI : ∀ f : R.arrows.category, I f = (pbComp (cartesianLift (F := X) E.base f.obj.hom) ((ι X S).map a) E'.fiber).symm.trans
        ((eqToIso (congrArg (fun w => (P.map w.op.toLoc).toFunctor.obj E'.fiber)
          (cartesianLift_comp_ι_map f.obj.hom a))).trans
          (pbComp ((ι X f.obj.left).map
            ((X.map f.obj.hom.op.toLoc).toFunctor.map a))
            (cartesianLift (F := X) E'.base f.obj.hom) E'.fiber)))
    (s : ∀ f : R.arrows.category,
        (P.map (cartesianLift (F := X) E.base f.obj.hom).op.toLoc).toFunctor.obj E.fiber ⟶
        (P.map (cartesianLift (F := X) E.base f.obj.hom).op.toLoc).toFunctor.obj
          ((P.map ((ι X S).map a).op.toLoc).toFunctor.obj E'.fiber))
    (hs : ∀ f : R.arrows.category, s f = (φ.hom f).fiber ≫ (T f ≫ (I f).inv))
    (h : Pseudofunctor.CoGrothendieck.domainCartesianLift E.base q.base ⟶ ⟨S, E.base⟩)
    (hh : h = cartesianLift (F := X) E.base q.base)
    (f : R.arrows.category)
    (hf : Pseudofunctor.CoGrothendieck.domainCartesianLift E.base q.base ⟶
      Pseudofunctor.CoGrothendieck.domainCartesianLift E.base f.obj.hom)
    (hhf : Eq (hf ≫ cartesianLift (F := X) E.base f.obj.hom) h)
    (harrow : (hf ≫ (ι X f.obj.left).map (φ.hom f).base) ≫
        cartesianLift (F := X) E'.base f.obj.hom =
      ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a)) ≫
        cartesianLift (F := X) E'.base q.base)
    (hJeq : h ≫ (ι X S).map a =
      ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a)) ≫
        cartesianLift (F := X) E'.base q.base) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s f) hf h h hhf hhf ≫
        ((pbComp h ((ι X S).map a) E'.fiber).symm.trans
          ((eqToIso (congrArg (fun w => (P.map w.op.toLoc).toFunctor.obj E'.fiber) hJeq)).trans
            (pbComp ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a))
              (cartesianLift (F := X) E'.base q.base) E'.fiber))).hom =
      (P.compIso (cartesianLift (F := X) E.base f.obj.hom).op hf.op h.op
          (by rw [← op_comp, hhf]) E.fiber).hom ≫
        (P.map hf.op.toLoc).toFunctor.map (φ.hom f).fiber ≫
        (P.compIso ((ι X f.obj.left).map (φ.hom f).base).op hf.op
            (hf ≫ (ι X f.obj.left).map (φ.hom f).base).op (by rw [← op_comp])
            ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj
              E'.fiber)).inv ≫
        (pbComp (hf ≫ (ι X f.obj.left).map (φ.hom f).base)
          (cartesianLift (F := X) E'.base f.obj.hom) E'.fiber).inv ≫
        pbEq harrow E'.fiber ≫
        (pbComp ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a))
          (cartesianLift (F := X) E'.base q.base) E'.fiber).hom := by
  rw [hs f, hT f, hI f]
  have hpb : ∀ {a c d : Pseudofunctor.CoGrothendieck X} (u : a ⟶ c) (w : c ⟶ d)
      (p : P.obj ⟨op d⟩),
      pbComp u w p = P.compIso w.op u.op (w.op ≫ u.op) rfl p := by
    intro a c d u w p
    exact congrArg (fun e => (Cat.Hom.toNatIso e).app p)
      (P.mapComp'_eq_mapComp w.op.toLoc u.op.toLoc).symm
  simp only [hpb, Pseudofunctor.LocallyDiscreteOpToCat.pullHom, pbEq,
    Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Iso.trans_inv, Iso.symm_inv,
    Pseudofunctor.compIso_hom, Pseudofunctor.compIso_inv]
  have key : ∀ {X0 X1 X2 X3 X4 : LocallyDiscrete X.CoGrothendieckᵒᵖ}
      (u1 : X0 ⟶ X1) (v1 : X1 ⟶ X2) (w : X2 ⟶ X3) (u2 : X0 ⟶ X4) (v2 v2r : X4 ⟶ X2)
      (fg1 fg2r fg2 : X0 ⟶ X2) (gh1 : X1 ⟶ X3) (gh2 : X4 ⟶ X3) (fgh1 fgh2 tgt : X0 ⟶ X3)
      (hfg1 : u1 ≫ v1 = fg1) (hfg2r : u2 ≫ v2r = fg2r) (hfg2 : u2 ≫ v2 = fg2)
      (hgh1 : v1 ≫ w = gh1) (hgh2 : v2 ≫ w = gh2)
      (hfgh1 : fg1 ≫ w = fgh1) (hfgh1' : u1 ≫ gh1 = fgh1)
      (hfgh2 : fg2 ≫ w = fgh2) (hfgh2' : u2 ≫ gh2 = fgh2)
      (e_g : v2 = v2r) (e_fg : fg1 = fg2r) (e_t1 : fgh1 = tgt) (e_t2 : fgh2 = tgt)
      (x : P.obj X0),
      (P.map w).toFunctor.map
          (eqToHom (congrArg (fun t => (P.map t).toFunctor.obj ((P.map u2).toFunctor.obj x)) e_g)) ≫
        (P.map w).toFunctor.map ((P.mapComp' u2 v2r fg2r hfg2r).inv.toNatTrans.app x) ≫
        (P.map w).toFunctor.map
          ((eqToIso (congrArg (fun t => (P.map t).toFunctor.obj x) e_fg)).inv) ≫
        (P.map w).toFunctor.map ((P.mapComp' u1 v1 fg1 hfg1).hom.toNatTrans.app x) ≫
        (P.mapComp' v1 w gh1 hgh1).inv.toNatTrans.app ((P.map u1).toFunctor.obj x) ≫
        (P.mapComp' u1 gh1 fgh1 hfgh1').inv.toNatTrans.app x ≫
        (eqToIso (congrArg (fun t => (P.map t).toFunctor.obj x) e_t1)).hom =
      (P.mapComp' v2 w gh2 hgh2).inv.toNatTrans.app ((P.map u2).toFunctor.obj x) ≫
        (P.mapComp' u2 gh2 fgh2 hfgh2').inv.toNatTrans.app x ≫
        eqToHom (congrArg (fun t => (P.map t).toFunctor.obj x) e_t2) := by
    intro X0 X1 X2 X3 X4 u1 v1 w u2 v2 v2r fg1 fg2r fg2 gh1 gh2 fgh1 fgh2 tgt
      hfg1 hfg2r hfg2 hgh1 hgh2 hfgh1 hfgh1' hfgh2 hfgh2' e_g e_fg e_t1 e_t2 x
    subst e_t1
    subst e_t2
    subst e_fg
    subst e_g
    have efg2 : fg1 = fg2 := hfg2r.symm.trans hfg2
    subst efg2
    simp
    have step1 : (P.map w).toFunctor.map ((P.mapComp' u1 v1 fg1 hfg1).hom.toNatTrans.app x) ≫
        (P.mapComp' v1 w gh1 hgh1).inv.toNatTrans.app ((P.map u1).toFunctor.obj x) ≫
        (P.mapComp' u1 gh1 fgh2 hfgh1').inv.toNatTrans.app x =
      (P.mapComp' fg1 w fgh2 hfgh1).inv.toNatTrans.app x := by
      rw [← Category.assoc,
        P.map_mapComp'_hom_app_comp_mapComp'_inv_app u1 v1 w fg1 gh1 fgh2 hfg1 hgh1 hfgh1
          hfgh1' x]
      simp
    rw [step1]
    have step2 := P.mapComp'_hom_app_comp_map_mapComp'_inv_app u2 v2 w fg1 gh2 fgh2
      hfg2r hgh2 hfgh1 hfgh2' x
    rw [← cancel_epi ((P.mapComp' v2 w gh2 hgh2).hom.toNatTrans.app
      ((P.map u2).toFunctor.obj x)), ← Category.assoc, step2]
    simp [Category.assoc]
  have htail := key (((ι X S).map a).op.toLoc) ((cartesianLift (F := X) E.base f.obj.hom).op.toLoc)
    hf.op.toLoc ((cartesianLift (F := X) E'.base f.obj.hom).op.toLoc)
    (((ι X f.obj.left).map (φ.hom f).base).op.toLoc)
    (((ι X f.obj.left).map ((X.map f.obj.hom.op.toLoc).toFunctor.map a)).op.toLoc)
    (((ι X S).map a).op.toLoc ≫ (cartesianLift (F := X) E.base f.obj.hom).op.toLoc)
    ((cartesianLift (F := X) E'.base f.obj.hom).op.toLoc ≫
      (((ι X f.obj.left).map ((X.map f.obj.hom.op.toLoc).toFunctor.map a)).op.toLoc))
    ((cartesianLift (F := X) E'.base f.obj.hom).op.toLoc ≫
      (((ι X f.obj.left).map (φ.hom f).base).op.toLoc))
    h.op.toLoc
    ((((ι X f.obj.left).map (φ.hom f).base).op.toLoc) ≫ hf.op.toLoc)
    (((ι X S).map a).op.toLoc ≫ h.op.toLoc)
    ((cartesianLift (F := X) E'.base f.obj.hom).op.toLoc ≫
      ((((ι X f.obj.left).map (φ.hom f).base).op.toLoc) ≫ hf.op.toLoc))
    ((cartesianLift (F := X) E'.base q.base).op.toLoc ≫
      (((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a)).op.toLoc))
    rfl rfl rfl
    (congrArg (fun u => u.op.toLoc) hhf) rfl
    (by simp only [← Quiver.Hom.comp_toLoc, ← op_comp, ← Category.assoc, hhf])
    rfl (Category.assoc _ _ _) rfl
    (congrArg (fun u => u.op.toLoc)
      (congrArg (fun u => (ι X f.obj.left).map u) (ha f).symm))
    (congrArg (fun u => u.op.toLoc) (cartesianLift_comp_ι_map f.obj.hom a))
    (congrArg (fun u => u.op.toLoc) hJeq)
    (congrArg (fun u => u.op.toLoc) harrow)
    E'.fiber
  have htail2 := congrArg (fun z => z ≫ (P.mapComp' (cartesianLift (F := X) E'.base q.base).op.toLoc
      (((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a)).op.toLoc)
      (((cartesianLift (F := X) E'.base q.base).op ≫
        ((ι X Yc.base).map ((X.map q.base.op.toLoc).toFunctor.map a)).op).toLoc)
      (by simp [Quiver.Hom.comp_toLoc])).hom.toNatTrans.app E'.fiber) htail
  simp only [Category.assoc] at htail2
  simp only [Category.assoc]
  exact congrArg (fun z => (P.mapComp' (cartesianLift (F := X) E.base f.obj.hom).op.toLoc
        hf.op.toLoc h.op.toLoc
        (by simp [← Quiver.Hom.comp_toLoc, ← op_comp, hhf])).hom.toNatTrans.app E.fiber ≫
      (P.map hf.op.toLoc).toFunctor.map (φ.hom f).fiber ≫ z) htail2

end HodgeAtoms.Stack
