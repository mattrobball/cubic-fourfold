module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.small_isom_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.atlas_ident_agree_locus
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.stack_morphism_descent.modification_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private theorem atlasIdent_extend_tail
    {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X)
    (S : StackOver (Spec (CommRingCat.of K)))
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
    (hBank : ∀ {D' : Scheme.{u}} (hD' : B.Contains D')
      (y' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op D'⟩)
      (φ' : y' ⟶ y'), φ' = 𝟙 y')
    {D : Scheme.{u}}
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op D⟩)
    {M : Scheme.{u}} (m : M ⟶ D)
    (φ : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left m.op).obj y ⟶
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left m.op).obj y)
    (hφfstIso : IsIso φ.fst)
    {Z : Scheme.{u}} (hZ : B.Contains Z) (w : Z ⟶ D)
    (γ : ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op Z⟩).toFunctor.obj
          (StacksBridge.mapObj w) ≅
        ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op Z⟩).toFunctor.obj
          (StacksBridge.mapObj w))
    (hptobj : ∀ {X0 D0 : Scheme.{u}} (p : X0 ⟶ D0) {G : SchPseudofunctor.{u}}
      (β : G.obj ⟨op D0⟩),
      ((pointTrans G D0 β).app ⟨op X0⟩).toFunctor.obj (StacksBridge.mapObj p) =
        (G.map p.op.toLoc).toFunctor.obj β)
    (γS : (S.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj y.fst ≅
      (S.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj y.fst)
    (hγSdef : γS = (eqToIso (hptobj w y.fst)).symm ≪≫ γ ≪≫ eqToIso (hptobj w y.fst))
    (huniv : ∀ (M0 : Scheme.{u}) (q : M0 ⟶ D)
      (i : ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op M0⟩).toFunctor.obj
            (StacksBridge.mapObj q) ≅
          ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op M0⟩).toFunctor.obj
            (StacksBridge.mapObj q)),
      ∃ (M' : Scheme.{u}) (c : M' ⟶ M0), Etale c ∧ Surjective c ∧
        ∃ r : M' ⟶ Z, r ≫ w = c ≫ q ∧
          HEq (StacksBridge.transpIso c i) (StacksBridge.transpIso r γ))
    (keyFormula : ∀ {T X0 D0 : Scheme.{u}} (t : T ⟶ X0) (x : X0 ⟶ D0)
      (y0 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op D0⟩)
      (δS : (S.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.fst ≅
        (S.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.fst),
      (νproj.left.app ⟨op T⟩).toFunctor.map
          ((eqToIso (hptobj (t ≫ x) y0.fst)).symm ≪≫
            StacksBridge.transpIso t
              (eqToIso (hptobj x y0.fst) ≪≫ δS ≪≫ (eqToIso (hptobj x y0.fst)).symm) ≪≫
            eqToIso (hptobj (t ≫ x) y0.fst)).hom ≫
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          (t ≫ x).op).obj y0).iso).hom =
      (νproj.left.app ⟨op T⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst) ≫
        (νproj.left.naturality t.op.toLoc).hom.toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0).fst) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map
          ((νproj.left.app ⟨op X0⟩).toFunctor.map δS.hom ≫
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
              x.op).obj y0).iso).hom) ≫
        (pHom.left.naturality t.op.toLoc).inv.toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0).snd) ≫
        (pHom.left.app ⟨op T⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd))
    (hγTgen : ∀ {T X0 D0 : Scheme.{u}} (t : T ⟶ X0) (x : X0 ⟶ D0)
      (y0 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op D0⟩)
      (δS : (S.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.fst ≅
        (S.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.fst),
      ((eqToIso (hptobj (t ≫ x) y0.fst)).symm ≪≫
          StacksBridge.transpIso t
            (eqToIso (hptobj x y0.fst) ≪≫ δS ≪≫ (eqToIso (hptobj x y0.fst)).symm) ≪≫
          eqToIso (hptobj (t ≫ x) y0.fst)).hom =
        ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst) ≫
          (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map δS.hom ≫
          ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.fst))
    : φ = 𝟙 _ := by
  have hφsnd : φ.snd = 𝟙 _ := Discrete.hom_eq
  haveI : IsIso φ.fst := hφfstIso
  let δφ : (S.X.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj y.fst ≅
      (S.X.toSchPseudofunctor.map m.op.toLoc).toFunctor.obj y.fst := @asIso _ _ _ _ φ.fst hφfstIso
  have hδφhom : δφ.hom = φ.fst := rfl
  let iφ : ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op M⟩).toFunctor.obj
        (StacksBridge.mapObj m) ≅
      ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op M⟩).toFunctor.obj
        (StacksBridge.mapObj m) :=
    eqToIso (hptobj m y.fst) ≪≫ δφ ≪≫ (eqToIso (hptobj m y.fst)).symm
  obtain ⟨M', c, hcE, hcS, r, hrw, hHEq⟩ := huniv M m iφ
  have hinnerγ : eqToIso (hptobj w y.fst) ≪≫ γS ≪≫ (eqToIso (hptobj w y.fst)).symm = γ := by
    rw [hγSdef]
    apply Iso.ext
    show eqToHom (hptobj w y.fst) ≫
        (eqToHom (hptobj w y.fst).symm ≫ γ.hom ≫ eqToHom (hptobj w y.fst)) ≫
        eqToHom (hptobj w y.fst).symm = γ.hom
    simp only [← Category.assoc, eqToHom_trans]
    simp
    have heq : ∀ (h : ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op Z⟩).toFunctor.obj
          (StacksBridge.mapObj w) =
        ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op Z⟩).toFunctor.obj
          (StacksBridge.mapObj w)), eqToHom h = 𝟙 _ := by
      intro h
      rw [Subsingleton.elim h rfl, eqToHom_refl]
    erw [Category.assoc γ.hom _ _, eqToHom_trans]
    exact (congrArg (γ.hom ≫ ·) (heq _)).trans (Category.comp_id γ.hom)
  let Gφ : (S.X.toSchPseudofunctor.map (c ≫ m).op.toLoc).toFunctor.obj y.fst ≅
      (S.X.toSchPseudofunctor.map (c ≫ m).op.toLoc).toFunctor.obj y.fst :=
    (eqToIso (hptobj (c ≫ m) y.fst)).symm ≪≫
      StacksBridge.transpIso c
        (eqToIso (hptobj m y.fst) ≪≫ δφ ≪≫ (eqToIso (hptobj m y.fst)).symm) ≪≫
      eqToIso (hptobj (c ≫ m) y.fst)
  let Gγ : (S.X.toSchPseudofunctor.map (r ≫ w).op.toLoc).toFunctor.obj y.fst ≅
      (S.X.toSchPseudofunctor.map (r ≫ w).op.toLoc).toFunctor.obj y.fst :=
    (eqToIso (hptobj (r ≫ w) y.fst)).symm ≪≫
      StacksBridge.transpIso r
        (eqToIso (hptobj w y.fst) ≪≫ γS ≪≫ (eqToIso (hptobj w y.fst)).symm) ≪≫
      eqToIso (hptobj (r ≫ w) y.fst)
  have hGφeq : Gφ = (eqToIso (hptobj (c ≫ m) y.fst)).symm ≪≫
      StacksBridge.transpIso c iφ ≪≫ eqToIso (hptobj (c ≫ m) y.fst) := rfl
  have hGγeq : Gγ = (eqToIso (hptobj (r ≫ w) y.fst)).symm ≪≫
      StacksBridge.transpIso r γ ≪≫ eqToIso (hptobj (r ≫ w) y.fst) := by
    show (eqToIso (hptobj (r ≫ w) y.fst)).symm ≪≫
        StacksBridge.transpIso r
          (eqToIso (hptobj w y.fst) ≪≫ γS ≪≫ (eqToIso (hptobj w y.fst)).symm) ≪≫
        eqToIso (hptobj (r ≫ w) y.fst) =
      (eqToIso (hptobj (r ≫ w) y.fst)).symm ≪≫
        StacksBridge.transpIso r γ ≪≫ eqToIso (hptobj (r ≫ w) y.fst)
    rw [hinnerγ]
    rfl
  have hGG : ∀ {q1 q2 : M' ⟶ D} (hq : q1 = q2)
      {a1 : ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op M'⟩).toFunctor.obj
              (StacksBridge.mapObj q1) ≅
            ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op M'⟩).toFunctor.obj
              (StacksBridge.mapObj q1)}
      {a2 : ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op M'⟩).toFunctor.obj
              (StacksBridge.mapObj q2) ≅
            ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op M'⟩).toFunctor.obj
              (StacksBridge.mapObj q2)}
      (ha : HEq a1 a2)
      {b1 : ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op M'⟩).toFunctor.obj
              (StacksBridge.mapObj q1) ≅
            (S.X.toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.fst}
      {b2 : ((pointTrans S.X.toSchPseudofunctor D y.fst).app ⟨op M'⟩).toFunctor.obj
              (StacksBridge.mapObj q2) ≅
            (S.X.toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.fst}
      (hb : HEq b1 b2), HEq (b1.symm ≪≫ a1 ≪≫ b1) (b2.symm ≪≫ a2 ≪≫ b2) := by
    intro q1 q2 hq a1 a2 ha b1 b2 hb
    subst hq
    apply heq_of_eq
    rw [eq_of_heq ha, eq_of_heq hb]
  have hb : HEq (eqToIso (hptobj (c ≫ m) y.fst)) (eqToIso (hptobj (r ≫ w) y.fst)) := by
    have hgen : ∀ {q1 q2 : M' ⟶ D} (hq : q1 = q2),
        HEq (eqToIso (hptobj q1 y.fst)) (eqToIso (hptobj q2 y.fst)) := by
      intro q1 q2 hq
      subst hq
      exact HEq.rfl
    exact hgen hrw.symm
  have hGφGγ : HEq Gφ Gγ := by
    rw [hGφeq, hGγeq]
    exact hGG hrw.symm hHEq hb
  have hRHSsimp : ∀ {T X0 D0 : Scheme.{u}} (t : T ⟶ X0) (x : X0 ⟶ D0)
      (y0 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op D0⟩),
      (νproj.left.app ⟨op T⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst) ≫
        (νproj.left.naturality t.op.toLoc).hom.toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0).fst) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map
          ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0).iso).hom) ≫
        (pHom.left.naturality t.op.toLoc).inv.toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0).snd) ≫
        (pHom.left.app ⟨op T⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd) =
      ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          (t ≫ x).op).obj y0).iso).hom) ≫
        (pHom.left.app ⟨op T⟩).toFunctor.map (𝟙 _) := by
    intro T X0 D0 t x y0
    erw [← Category.assoc
      (((W.W.toStackOver X).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map
        ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          x.op).obj y0).iso).hom))
      ((pHom.left.naturality t.op.toLoc).inv.toNatTrans.app
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          x.op).obj y0).snd))
      ((pHom.left.app ⟨op T⟩).toFunctor.map
        (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd)),
      ← Category.assoc
        ((νproj.left.naturality t.op.toLoc).hom.toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0).fst))
        ((((W.W.toStackOver X).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map
            ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
              x.op).obj y0).iso).hom)) ≫
          ((pHom.left.naturality t.op.toLoc).inv.toNatTrans.app
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
              x.op).obj y0).snd)))
        ((pHom.left.app ⟨op T⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd)),
      ← TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u} νproj.left pHom.left t.op
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          x.op).obj y0)),
      ← Category.assoc
        ((νproj.left.app ⟨op T⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst))
        ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left t.op
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0))).hom)
        ((pHom.left.app ⟨op T⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd)),
      TauCeti.Stack.twoFiberProduct.mapComp_w.{u + 1, u} νproj.left pHom.left
        x.op t.op (t ≫ x).op rfl y0,
      Category.assoc
        ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left
          (t ≫ x).op y0).hom)
        ((pHom.left.app ⟨op T⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.snd))
        ((pHom.left.app ⟨op T⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd)),
      ← Functor.map_comp (pHom.left.app ⟨op T⟩).toFunctor
        (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.snd)
        (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd),
      CategoryTheory.Cat.Hom.hom_inv_id_toNatTrans_app
        ((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl) y0.snd,
      (pHom.left.app ⟨op T⟩).toFunctor.map_id,
      TauCeti.Stack.twoFiberProduct.map_obj_iso.{u + 1, u} νproj.left pHom.left
        (t ≫ x).op y0]
    rfl
  have hcompatφ : (νproj.left.app ⟨op M⟩).toFunctor.map φ.fst ≫
        ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          m.op).obj y).iso).hom) =
      ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          m.op).obj y).iso).hom) ≫
        (pHom.left.app ⟨op M⟩).toFunctor.map (𝟙 _) := by
    have h := φ.w
    rw [hφsnd] at h
    exact h
  have hEqC : (νproj.left.app ⟨op M'⟩).toFunctor.map Gφ.hom ≫
        ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          (c ≫ m).op).obj y).iso).hom) =
      ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          (c ≫ m).op).obj y).iso).hom) ≫
        (pHom.left.app ⟨op M'⟩).toFunctor.map (𝟙 _) := by
    have hk := keyFormula c m y δφ
    refine hk.trans ?_
    erw [hδφhom, hcompatφ,
      Functor.map_comp
        ((W.W.toStackOver X).X.toSchPseudofunctor.map c.op.toLoc).toFunctor
        ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          m.op).obj y).iso).hom)
        ((pHom.left.app ⟨op M⟩).toFunctor.map
          (𝟙 (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            m.op).obj y).snd))),
      (pHom.left.app ⟨op M⟩).toFunctor.map_id,
      ((W.W.toStackOver X).X.toSchPseudofunctor.map c.op.toLoc).toFunctor.map_id,
      Category.comp_id]
    exact hRHSsimp c m y
  have hHEqu : ∀ {q1 q2 : M' ⟶ D} (hq : q1 = q2)
      {a1 : (S.X.toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.fst ≅
            (S.X.toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.fst}
      {a2 : (S.X.toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.fst ≅
            (S.X.toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.fst}
      (ha : HEq a1 a2),
      HEq ((νproj.left.app ⟨op M'⟩).toFunctor.map a1.hom ≫
            ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
              q1.op).obj y).iso).hom))
          ((νproj.left.app ⟨op M'⟩).toFunctor.map a2.hom ≫
            ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
              q2.op).obj y).iso).hom)) ∧
      HEq ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
              q1.op).obj y).iso).hom ≫
            (pHom.left.app ⟨op M'⟩).toFunctor.map
              (𝟙 (((schemeStack U).toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.snd)))
          ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
              q2.op).obj y).iso).hom ≫
            (pHom.left.app ⟨op M'⟩).toFunctor.map
              (𝟙 (((schemeStack U).toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.snd))) := by
    intro q1 q2 hq a1 a2 ha
    subst hq
    constructor
    · exact heq_of_eq (congrArg (fun a =>
        (νproj.left.app ⟨op M'⟩).toFunctor.map a.hom ≫
          ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            q1.op).obj y).iso).hom)) (eq_of_heq ha))
    · exact HEq.rfl
  have hEqcast : ∀ {q1 q2 : M' ⟶ D} (hq : q1 = q2)
      {u1 : (νproj.left.app ⟨op M'⟩).toFunctor.obj
              ((S.X.toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.fst) ⟶
            (pHom.left.app ⟨op M'⟩).toFunctor.obj
              (((schemeStack U).toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.snd)}
      {u2 : (νproj.left.app ⟨op M'⟩).toFunctor.obj
              ((S.X.toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.fst) ⟶
            (pHom.left.app ⟨op M'⟩).toFunctor.obj
              (((schemeStack U).toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.snd)}
      {v1 : (νproj.left.app ⟨op M'⟩).toFunctor.obj
              ((S.X.toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.fst) ⟶
            (pHom.left.app ⟨op M'⟩).toFunctor.obj
              (((schemeStack U).toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.snd)}
      {v2 : (νproj.left.app ⟨op M'⟩).toFunctor.obj
              ((S.X.toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.fst) ⟶
            (pHom.left.app ⟨op M'⟩).toFunctor.obj
              (((schemeStack U).toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.snd)}
      (hu : HEq u1 u2) (hv : HEq v1 v2) (h : u1 = v1), u2 = v2 := by
    intro q1 q2 hq u1 u2 v1 v2 hu hv h
    subst hq
    exact (eq_of_heq hu).symm.trans (h.trans (eq_of_heq hv))
  have hEqStar : (νproj.left.app ⟨op M'⟩).toFunctor.map Gγ.hom ≫
        ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          (r ≫ w).op).obj y).iso).hom) =
      ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          (r ≫ w).op).obj y).iso).hom) ≫
        (pHom.left.app ⟨op M'⟩).toFunctor.map (𝟙 _) :=
    hEqcast hrw.symm (hHEqu hrw.symm hGφGγ).1 (hHEqu hrw.symm hGφGγ).2 hEqC
  let e1 : (νproj.left.app ⟨op Z⟩).toFunctor.obj
        ((S.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj y.fst) ≅
      (pHom.left.app ⟨op Z⟩).toFunctor.obj
        (((schemeStack U).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj y.snd) :=
    (νproj.left.app ⟨op Z⟩).toFunctor.mapIso γS ≪≫
      (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
        w.op).obj y).iso)
  let e2 : (νproj.left.app ⟨op Z⟩).toFunctor.obj
        ((S.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj y.fst) ≅
      (pHom.left.app ⟨op Z⟩).toFunctor.obj
        (((schemeStack U).toSchPseudofunctor.map w.op.toLoc).toFunctor.obj y.snd) :=
    (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
      w.op).obj y).iso)
  obtain ⟨E, ι, hE, hιmono, hagree⟩ :=
    atlasIdent_agreeLocus B (W.W.toStackOver X) h𝒳 hZ e1 e2
  have he1hom : e1.hom = (νproj.left.app ⟨op Z⟩).toFunctor.map γS.hom ≫
      ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
        w.op).obj y).iso).hom) := rfl
  have hιagree : ((W.W.toStackOver X).X.toSchPseudofunctor.map ι.op.toLoc).toFunctor.map
        ((νproj.left.app ⟨op Z⟩).toFunctor.map γS.hom ≫
          ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            w.op).obj y).iso).hom)) =
      ((W.W.toStackOver X).X.toSchPseudofunctor.map ι.op.toLoc).toFunctor.map
        ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          w.op).obj y).iso).hom) := by
    have h := (hagree E ι).mp ⟨𝟙 E, Category.id_comp ι⟩
    rw [he1hom] at h
    exact h
  have hΨcompat : (νproj.left.app ⟨op E⟩).toFunctor.map
        ((eqToIso (hptobj (ι ≫ w) y.fst)).symm ≪≫
          StacksBridge.transpIso ι
            (eqToIso (hptobj w y.fst) ≪≫ γS ≪≫ (eqToIso (hptobj w y.fst)).symm) ≪≫
          eqToIso (hptobj (ι ≫ w) y.fst)).hom ≫
      ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
        (ι ≫ w).op).obj y).iso).hom) =
    ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
        (ι ≫ w).op).obj y).iso).hom) ≫
      (pHom.left.app ⟨op E⟩).toFunctor.map (𝟙 _) := by
    have hk := keyFormula ι w y γS
    refine hk.trans ?_
    erw [hιagree]
    exact hRHSsimp ι w y
  let ΨE : (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
        (ι ≫ w).op).obj y)) ⟶
      (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
        (ι ≫ w).op).obj y)) :=
    ⟨((eqToIso (hptobj (ι ≫ w) y.fst)).symm ≪≫
        StacksBridge.transpIso ι
          (eqToIso (hptobj w y.fst) ≪≫ γS ≪≫ (eqToIso (hptobj w y.fst)).symm) ≪≫
        eqToIso (hptobj (ι ≫ w) y.fst)).hom, 𝟙 _, hΨcompat⟩
  have hΨE : ΨE = 𝟙 _ := hBank hE _ ΨE
  have hGγE : ((eqToIso (hptobj (ι ≫ w) y.fst)).symm ≪≫
        StacksBridge.transpIso ι
          (eqToIso (hptobj w y.fst) ≪≫ γS ≪≫ (eqToIso (hptobj w y.fst)).symm) ≪≫
        eqToIso (hptobj (ι ≫ w) y.fst)).hom = 𝟙 _ :=
    congrArg (fun φ => φ.fst) hΨE
  have hιmap : (S.X.toSchPseudofunctor.map ι.op.toLoc).toFunctor.map γS.hom = 𝟙 _ := by
    have hγTι := hγTgen ι w y γS
    have hΦhomι : ((S.X.toSchPseudofunctor.mapComp' w.op.toLoc ι.op.toLoc
          (ι ≫ w).op.toLoc rfl).hom.toNatTrans.app y.fst) ≫
        ((S.X.toSchPseudofunctor.mapComp' w.op.toLoc ι.op.toLoc
          (ι ≫ w).op.toLoc rfl).inv.toNatTrans.app y.fst) = 𝟙 _ :=
      CategoryTheory.Cat.Hom.hom_inv_id_toNatTrans_app _ _
    haveI : IsIso ((S.X.toSchPseudofunctor.mapComp' w.op.toLoc ι.op.toLoc
        (ι ≫ w).op.toLoc rfl).hom.toNatTrans.app y.fst) :=
      inferInstanceAs (IsIso (((Cat.Hom.toNatIso
        (S.X.toSchPseudofunctor.mapComp' w.op.toLoc ι.op.toLoc
          (ι ≫ w).op.toLoc rfl)).app y.fst).hom))
    haveI : IsIso ((S.X.toSchPseudofunctor.mapComp' w.op.toLoc ι.op.toLoc
        (ι ≫ w).op.toLoc rfl).inv.toNatTrans.app y.fst) :=
      inferInstanceAs (IsIso (((Cat.Hom.toNatIso
        (S.X.toSchPseudofunctor.mapComp' w.op.toLoc ι.op.toLoc
          (ι ≫ w).op.toLoc rfl)).app y.fst).inv))
    have h3 : ((S.X.toSchPseudofunctor.mapComp' w.op.toLoc ι.op.toLoc
          (ι ≫ w).op.toLoc rfl).hom.toNatTrans.app y.fst) ≫
        (((S.X.toSchPseudofunctor.map ι.op.toLoc).toFunctor.map γS.hom) ≫
          ((S.X.toSchPseudofunctor.mapComp' w.op.toLoc ι.op.toLoc
            (ι ≫ w).op.toLoc rfl).inv.toNatTrans.app y.fst)) =
      ((S.X.toSchPseudofunctor.mapComp' w.op.toLoc ι.op.toLoc
          (ι ≫ w).op.toLoc rfl).hom.toNatTrans.app y.fst) ≫
        ((S.X.toSchPseudofunctor.mapComp' w.op.toLoc ι.op.toLoc
          (ι ≫ w).op.toLoc rfl).inv.toNatTrans.app y.fst) := by
      rw [← hγTι, hGγE, hΦhomι]
      rfl
    have h4 := (cancel_epi _).mp h3
    exact (cancel_mono _).mp (h4.trans (Category.id_comp _).symm)
  have hW : ((W.W.toStackOver X).X.toSchPseudofunctor.map r.op.toLoc).toFunctor.map
        ((νproj.left.app ⟨op Z⟩).toFunctor.map γS.hom ≫
          ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            w.op).obj y).iso).hom)) =
      ((W.W.toStackOver X).X.toSchPseudofunctor.map r.op.toLoc).toFunctor.map
        ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          w.op).obj y).iso).hom) := by
    have hcancel : (νproj.left.app ⟨op M'⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.mapComp' w.op.toLoc r.op.toLoc
            (r ≫ w).op.toLoc rfl).hom.toNatTrans.app y.fst) ≫
        (νproj.left.naturality r.op.toLoc).hom.toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            w.op).obj y).fst) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map r.op.toLoc).toFunctor.map
          ((νproj.left.app ⟨op Z⟩).toFunctor.map γS.hom ≫
            ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
              w.op).obj y).iso).hom)) ≫
        (pHom.left.naturality r.op.toLoc).inv.toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            w.op).obj y).snd) ≫
        (pHom.left.app ⟨op M'⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp' w.op.toLoc r.op.toLoc
            (r ≫ w).op.toLoc rfl).inv.toNatTrans.app y.snd) =
      (νproj.left.app ⟨op M'⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.mapComp' w.op.toLoc r.op.toLoc
            (r ≫ w).op.toLoc rfl).hom.toNatTrans.app y.fst) ≫
        (νproj.left.naturality r.op.toLoc).hom.toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            w.op).obj y).fst) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map r.op.toLoc).toFunctor.map
          ((((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            w.op).obj y).iso).hom) ≫
        (pHom.left.naturality r.op.toLoc).inv.toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            w.op).obj y).snd) ≫
        (pHom.left.app ⟨op M'⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp' w.op.toLoc r.op.toLoc
            (r ≫ w).op.toLoc rfl).inv.toNatTrans.app y.snd) :=
      (keyFormula r w y γS).symm.trans (hEqStar.trans (hRHSsimp r w y).symm)
    have h2 := (Iso.cancel_iso_hom_left
      ((νproj.left.app ⟨op M'⟩).toFunctor.mapIso
        ((Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapComp' w.op.toLoc r.op.toLoc
          (r ≫ w).op.toLoc rfl)).app y.fst)) _ _).mp hcancel
    have h3 := (Iso.cancel_iso_hom_left
      ((Cat.Hom.toNatIso (νproj.left.naturality r.op.toLoc)).app
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          w.op).obj y).fst)) _ _).mp h2
    exact (Iso.cancel_iso_hom_right _ _
      (((Cat.Hom.toNatIso (pHom.left.naturality r.op.toLoc)).app
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            w.op).obj y).snd)).symm ≪≫
        ((pHom.left.app ⟨op M'⟩).toFunctor.mapIso
          ((Cat.Hom.toNatIso ((schemeStack U).toSchPseudofunctor.mapComp' w.op.toLoc
            r.op.toLoc (r ≫ w).op.toLoc rfl)).app y.snd)).symm)).mp h3
  obtain ⟨r', hr'⟩ := (hagree M' r).mpr hW
  have hrmap : (S.X.toSchPseudofunctor.map r.op.toLoc).toFunctor.map γS.hom = 𝟙 _ := by
    have hnatΦ := (S.X.toSchPseudofunctor.mapComp' ι.op.toLoc r'.op.toLoc
      (r' ≫ ι).op.toLoc rfl).hom.toNatTrans.naturality γS.hom
    have hnatΦ2 : (S.X.toSchPseudofunctor.map (r' ≫ ι).op.toLoc).toFunctor.map γS.hom ≫
        ((S.X.toSchPseudofunctor.mapComp' ι.op.toLoc r'.op.toLoc
          (r' ≫ ι).op.toLoc rfl).hom.toNatTrans.app
          ((S.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj y.fst)) =
      ((S.X.toSchPseudofunctor.mapComp' ι.op.toLoc r'.op.toLoc
          (r' ≫ ι).op.toLoc rfl).hom.toNatTrans.app
          ((S.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj y.fst)) ≫
        (S.X.toSchPseudofunctor.map r'.op.toLoc).toFunctor.map
          ((S.X.toSchPseudofunctor.map ι.op.toLoc).toFunctor.map γS.hom) := hnatΦ
    rw [hιmap, (S.X.toSchPseudofunctor.map r'.op.toLoc).toFunctor.map_id] at hnatΦ2
    erw [Category.comp_id] at hnatΦ2
    haveI : IsIso ((S.X.toSchPseudofunctor.mapComp' ι.op.toLoc r'.op.toLoc
          (r' ≫ ι).op.toLoc rfl).hom.toNatTrans.app
          ((S.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj y.fst)) :=
      inferInstanceAs (IsIso (((Cat.Hom.toNatIso
        (S.X.toSchPseudofunctor.mapComp' ι.op.toLoc r'.op.toLoc
          (r' ≫ ι).op.toLoc rfl)).app
          ((S.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj y.fst)).hom))
    have h6 : (S.X.toSchPseudofunctor.map (r' ≫ ι).op.toLoc).toFunctor.map γS.hom = 𝟙 _ :=
      (cancel_mono _).mp (hnatΦ2.trans (Category.id_comp _).symm)
    have hgen : ∀ {q1 q2 : M' ⟶ Z} (hq : q1 = q2),
        (S.X.toSchPseudofunctor.map q1.op.toLoc).toFunctor.map γS.hom = 𝟙 _ →
        (S.X.toSchPseudofunctor.map q2.op.toLoc).toFunctor.map γS.hom = 𝟙 _ := by
      intro q1 q2 hq h
      subst hq
      exact h
    exact hgen hr' h6
  have hGγr : ((eqToIso (hptobj (r ≫ w) y.fst)).symm ≪≫
        StacksBridge.transpIso r
          (eqToIso (hptobj w y.fst) ≪≫ γS ≪≫ (eqToIso (hptobj w y.fst)).symm) ≪≫
        eqToIso (hptobj (r ≫ w) y.fst)).hom = 𝟙 _ := by
    have hγTr := hγTgen r w y γS
    rw [hγTr, hrmap]
    erw [Category.id_comp,
      CategoryTheory.Cat.Hom.hom_inv_id_toNatTrans_app
        (S.X.toSchPseudofunctor.mapComp' w.op.toLoc r.op.toLoc (r ≫ w).op.toLoc rfl) y.fst]
    rfl
  have hGφhom : Gφ.hom = 𝟙 _ := by
    have hgen1 : ∀ {q1 q2 : M' ⟶ D} (hq : q1 = q2)
        {a1 : (S.X.toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.fst ≅
              (S.X.toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.fst}
        {a2 : (S.X.toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.fst ≅
              (S.X.toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.fst}
        (ha : HEq a1 a2), HEq a1.hom a2.hom := by
      intro q1 q2 hq a1 a2 ha
      subst hq
      exact heq_of_eq (congrArg Iso.hom (eq_of_heq ha))
    have hgen2 : ∀ {q1 q2 : M' ⟶ D} (hq : q1 = q2),
        HEq (𝟙 ((S.X.toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.fst))
            (𝟙 ((S.X.toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.fst)) := by
      intro q1 q2 hq
      subst hq
      exact HEq.rfl
    have hcastS : ∀ {q1 q2 : M' ⟶ D} (hq : q1 = q2)
        {u1 : (S.X.toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.fst ⟶
              (S.X.toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.fst}
        {u2 : (S.X.toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.fst ⟶
              (S.X.toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.fst}
        {v1 : (S.X.toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.fst ⟶
              (S.X.toSchPseudofunctor.map q1.op.toLoc).toFunctor.obj y.fst}
        {v2 : (S.X.toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.fst ⟶
              (S.X.toSchPseudofunctor.map q2.op.toLoc).toFunctor.obj y.fst}
        (hu : HEq u1 u2) (hv : HEq v1 v2) (h : u1 = v1), u2 = v2 := by
      intro q1 q2 hq u1 u2 v1 v2 hu hv h
      subst hq
      exact (eq_of_heq hu).symm.trans (h.trans (eq_of_heq hv))
    exact hcastS hrw (hgen1 hrw hGφGγ.symm) (hgen2 hrw) hGγr
  have hcmap : (S.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.map φ.fst = 𝟙 _ := by
    have hγTc := hγTgen c m y δφ
    rw [hδφhom] at hγTc
    have hΦhomc : ((S.X.toSchPseudofunctor.mapComp' m.op.toLoc c.op.toLoc
          (c ≫ m).op.toLoc rfl).hom.toNatTrans.app y.fst) ≫
        ((S.X.toSchPseudofunctor.mapComp' m.op.toLoc c.op.toLoc
          (c ≫ m).op.toLoc rfl).inv.toNatTrans.app y.fst) = 𝟙 _ :=
      CategoryTheory.Cat.Hom.hom_inv_id_toNatTrans_app _ _
    have h3 : ((S.X.toSchPseudofunctor.mapComp' m.op.toLoc c.op.toLoc
          (c ≫ m).op.toLoc rfl).hom.toNatTrans.app y.fst) ≫
        (((S.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.map φ.fst) ≫
          ((S.X.toSchPseudofunctor.mapComp' m.op.toLoc c.op.toLoc
            (c ≫ m).op.toLoc rfl).inv.toNatTrans.app y.fst)) =
      ((S.X.toSchPseudofunctor.mapComp' m.op.toLoc c.op.toLoc
          (c ≫ m).op.toLoc rfl).hom.toNatTrans.app y.fst) ≫
        ((S.X.toSchPseudofunctor.mapComp' m.op.toLoc c.op.toLoc
          (c ≫ m).op.toLoc rfl).inv.toNatTrans.app y.fst) := by
      erw [← hγTc, hΦhomc]
      exact hGφhom
    have h4 := (Iso.cancel_iso_hom_left
      ((Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapComp' m.op.toLoc c.op.toLoc
        (c ≫ m).op.toLoc rfl)).app y.fst) _ _).mp h3
    exact (Iso.cancel_iso_hom_right _ _
      (((Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapComp' m.op.toLoc c.op.toLoc
        (c ≫ m).op.toLoc rfl)).app y.fst).symm)).mp
      (h4.trans (Category.id_comp _).symm)
  have hφfst : φ.fst = 𝟙 _ := by
    refine StacksBridge.eq_of_pullback_map_eq_of_etale_surjective c hcE hcS ?_
    erw [hcmap, (S.X.toSchPseudofunctor.map c.op.toLoc).toFunctor.map_id]
  exact CategoricalPullback.Hom.ext hφfst hφsnd

/-- Extension step of `atlas_ident_rigid`: assuming the bank rigidity at every scheme of `B`,
an automorphism of the pullback of an object of `S ×_W U` along an arbitrary morphism
`m : M ⟶ D` is the identity. The first component is pulled back from the universal automorphism
over a small Isom chart in `B` of the algebraic stack `S`, cut down by the agreement locus in `W`
so that it is an automorphism of a product object over a scheme of `B`; the second component is
automatic since the scheme stack has discrete fibres; descent along the étale surjection of the
chart gives the identity. -/
@[blueprint "atlas_ident_extend"]
theorem atlasIdent_extend
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X)
    (S : StackOver (Spec (CommRingCat.of K))) (hSAlg : IsAlgebraicStack S.X)
    (hAS : ∃ (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (V : (Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS)ᵒᵖ ⥤ Type u)
    (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩ (W.W.toStackOver X))
    (F : ∀ T : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS,
        Discrete (V.obj (op T)) ⥤
          ((StacksBridge.toCatFiberedInGroupoids B _ hS
            (StackOver.twoFibreProduct νproj pHom)).val.p).Fiber T)
    (hF : ∀ T, (F T).IsEquivalence)
    (hBank : ∀ {D' : Scheme.{u}} (hD' : B.Contains D')
      (y' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op D'⟩)
      (φ' : y' ⟶ y'), φ' = 𝟙 y')
    {D : Scheme.{u}} (hD : B.Contains D)
    (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op D⟩)
    {M : Scheme.{u}} (m : M ⟶ D)
    (φ : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left m.op).obj y ⟶
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left m.op).obj y) :
    φ = 𝟙 _ := by
  obtain ⟨Z, hZ, w, γ, huniv⟩ :=
    StacksBridge.exists_small_isom_chart B S hSAlg hAS hD y.fst y.fst
  have hptobj : ∀ {X0 D0 : Scheme.{u}} (p : X0 ⟶ D0) {G : SchPseudofunctor.{u}}
      (β : G.obj ⟨op D0⟩),
      ((pointTrans G D0 β).app ⟨op X0⟩).toFunctor.obj (StacksBridge.mapObj p) =
        (G.map p.op.toLoc).toFunctor.obj β := by
    intro X0 D0 p G β
    rw [StacksBridge.mapObj_eq]
    rfl
  let γS : ((S.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj y.fst ≅
      (S.X.toSchPseudofunctor.map w.op.toLoc).toFunctor.obj y.fst) :=
    (eqToIso (hptobj w y.fst)).symm ≪≫ γ ≪≫ eqToIso (hptobj w y.fst)
  haveI : IsGroupoid (S.X.toSchPseudofunctor.obj ⟨op M⟩) := S.X.isGroupoid M
  have hφfstIso : IsIso φ.fst := by infer_instance
  have hobjEquiv : ∀ {X0 D0 : Scheme.{u}} (p : X0 ⟶ D0),
      CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0) (op X0)
        (StacksBridge.mapObj p) = p := by
    intro X0 D0 p
    rw [StacksBridge.mapObj_eq]
    rfl
  have hptobj' : ∀ {X0 D0 : Scheme.{u}} (p : X0 ⟶ D0) {G : SchPseudofunctor.{u}}
      (β : G.obj ⟨op D0⟩),
      ((pointTrans G D0 β).app ⟨op X0⟩).toFunctor.obj (StacksBridge.mapObj p) =
        (G.map (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
          (op X0) (StacksBridge.mapObj p)).op.toLoc).toFunctor.obj β := by
    intro X0 D0 p G β
    exact (hptobj p β).trans
      (congrArg (fun q => (G.map q.op.toLoc).toFunctor.obj β) (hobjEquiv p).symm)
  have hptobj_comp : ∀ {T X D0 : Scheme.{u}} (t : T ⟶ X) (x : X ⟶ D0)
      {G : SchPseudofunctor.{u}} (β : G.obj ⟨op D0⟩),
      ((pointTrans G D0 β).app ⟨op T⟩).toFunctor.obj (StacksBridge.mapObj (t ≫ x)) =
        (G.map (t ≫ CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
          (op X) (StacksBridge.mapObj x)).op.toLoc).toFunctor.obj β := by
    intro T X D0 t x G β
    exact (hptobj (t ≫ x) β).trans
      (congrArg (fun q => (G.map q.op.toLoc).toFunctor.obj β)
        (congrArg (t ≫ ·) (hobjEquiv x).symm))
  have happHom : ∀ {T X D0 : Scheme.{u}} (t : T ⟶ X) (x : X ⟶ D0)
      {G : SchPseudofunctor.{u}} (β : G.obj ⟨op D0⟩),
      (StacksBridge.appCompIso (pointTrans G D0 β) t x).hom =
        eqToHom (hptobj_comp t x β) ≫
          ((G.mapComp'
            (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
              (op X) (StacksBridge.mapObj x)).op.toLoc
            t.op.toLoc
            ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
              (op X) (StacksBridge.mapObj x)).op.toLoc ≫ t.op.toLoc)
            rfl).hom.toNatTrans.app β) ≫
          eqToHom (congrArg (G.map t.op.toLoc).toFunctor.obj (hptobj' x β)).symm := by
    intro T X D0 t x G β
    have e1 : eqToHom ((hptobj_comp t x β).symm.trans
        (congrArg ((pointTrans G D0 β).app ⟨op T⟩).toFunctor.obj
          (StacksBridge.schemeStack_map_toLoc_mapObj t.op x)).symm) = 𝟙 _ :=
      eqToHom_refl _ _
    have e2 : eqToHom ((hptobj_comp t x β).symm.trans (hptobj_comp t x β)) = 𝟙 _ :=
      eqToHom_refl _ _
    have e3 : eqToHom (congrArg (G.map t.op.toLoc).toFunctor.obj (hptobj' x β)).symm = 𝟙 _ :=
      eqToHom_refl _ _
    rw [StacksBridge.appCompIso_hom]
    have hnat := pointTrans_naturality_hom_app G D0 β t.op.toLoc (StacksBridge.mapObj x)
    rw [hnat, ← Pseudofunctor.mapComp'_eq_mapComp,
      ← CategoryTheory.cancel_epi (eqToHom (hptobj_comp t x β).symm)]
    refine (CategoryTheory.eqToHom_trans_assoc _ _ _).trans ?_
    refine Eq.trans ?_ (CategoryTheory.eqToHom_trans_assoc _ _ _).symm
    rw [e1, e2, e3]
    show 𝟙 ((G.map
        ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
          (op X) (StacksBridge.mapObj x)).op.toLoc ≫ t.op.toLoc)).toFunctor.obj β) ≫
        ((G.mapComp'
          (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
            (op X) (StacksBridge.mapObj x)).op.toLoc
          t.op.toLoc
          ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
            (op X) (StacksBridge.mapObj x)).op.toLoc ≫ t.op.toLoc)
          rfl).hom.toNatTrans.app β) =
      𝟙 ((G.map
          ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
            (op X) (StacksBridge.mapObj x)).op.toLoc ≫ t.op.toLoc)).toFunctor.obj β) ≫
        ((G.mapComp'
          (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
            (op X) (StacksBridge.mapObj x)).op.toLoc
          t.op.toLoc
          ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
            (op X) (StacksBridge.mapObj x)).op.toLoc ≫ t.op.toLoc)
          rfl).hom.toNatTrans.app β) ≫ 𝟙 _
    simp only [Category.id_comp]
    exact (Category.comp_id
      ((G.mapComp'
        (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
          (op X) (StacksBridge.mapObj x)).op.toLoc
        t.op.toLoc
        ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
          (op X) (StacksBridge.mapObj x)).op.toLoc ≫ t.op.toLoc)
        rfl).hom.toNatTrans.app β)).symm
  have happIso : ∀ {T X D0 : Scheme.{u}} (t : T ⟶ X) (x : X ⟶ D0)
      {G : SchPseudofunctor.{u}} (β : G.obj ⟨op D0⟩),
      StacksBridge.appCompIso (pointTrans G D0 β) t x =
        eqToIso (hptobj_comp t x β) ≪≫
          ((Cat.Hom.toNatIso (G.mapComp'
            (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
              (op X) (StacksBridge.mapObj x)).op.toLoc
            t.op.toLoc
            ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
              (op X) (StacksBridge.mapObj x)).op.toLoc ≫ t.op.toLoc)
            rfl)).app β) ≪≫
          (eqToIso (congrArg (G.map t.op.toLoc).toFunctor.obj (hptobj' x β))).symm := by
    intro T X D0 t x G β
    apply Iso.ext
    simp [happHom t x β]
    rfl
  have happInv : ∀ {T X D0 : Scheme.{u}} (t : T ⟶ X) (x : X ⟶ D0)
      {G : SchPseudofunctor.{u}} (β : G.obj ⟨op D0⟩),
      (StacksBridge.appCompIso (pointTrans G D0 β) t x).inv =
        eqToHom (congrArg (G.map t.op.toLoc).toFunctor.obj (hptobj' x β)) ≫
          ((G.mapComp'
            (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
              (op X) (StacksBridge.mapObj x)).op.toLoc
            t.op.toLoc
            ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
              (op X) (StacksBridge.mapObj x)).op.toLoc ≫ t.op.toLoc)
            rfl).inv.toNatTrans.app β) ≫
          eqToHom (hptobj_comp t x β).symm := by
    intro T X D0 t x G β
    rw [happIso t x β]
    simp
    rfl
  have hΦtr : ∀ {T X D0 : Scheme.{u}} (t : T ⟶ X) {G : SchPseudofunctor.{u}}
      (β : G.obj ⟨op D0⟩) {a a' : X ⟶ D0} (h : a = a'),
      ((G.mapComp' a.op.toLoc t.op.toLoc (a.op.toLoc ≫ t.op.toLoc) rfl).hom.toNatTrans.app β) ≫
        eqToHom (congrArg (fun q : X ⟶ D0 => (G.map t.op.toLoc).toFunctor.obj
          ((G.map q.op.toLoc).toFunctor.obj β)) h) =
      eqToHom (congrArg (fun q : X ⟶ D0 => (G.map (t ≫ q).op.toLoc).toFunctor.obj β)
        h) ≫
        ((G.mapComp' a'.op.toLoc t.op.toLoc (a'.op.toLoc ≫ t.op.toLoc) rfl).hom.toNatTrans.app β) := by
    intro T X D0 t G β a a' h
    subst h
    simp only [CategoryTheory.eqToHom_refl, Category.comp_id]
    exact (Category.id_comp
      ((G.mapComp' a.op.toLoc t.op.toLoc (a.op.toLoc ≫ t.op.toLoc) rfl).hom.toNatTrans.app β)).symm
  have hΦtrInv : ∀ {T X D0 : Scheme.{u}} (t : T ⟶ X) {G : SchPseudofunctor.{u}}
      (β : G.obj ⟨op D0⟩) {a a' : X ⟶ D0} (h : a = a'),
      eqToHom (congrArg (fun q : X ⟶ D0 => (G.map t.op.toLoc).toFunctor.obj
          ((G.map q.op.toLoc).toFunctor.obj β)) h).symm ≫
        ((G.mapComp' a.op.toLoc t.op.toLoc (a.op.toLoc ≫ t.op.toLoc) rfl).inv.toNatTrans.app β) =
      ((G.mapComp' a'.op.toLoc t.op.toLoc (a'.op.toLoc ≫ t.op.toLoc) rfl).inv.toNatTrans.app β) ≫
        eqToHom (congrArg (fun q : X ⟶ D0 => (G.map (t ≫ q).op.toLoc).toFunctor.obj β)
          h).symm := by
    intro T X D0 t G β a a' h
    subst h
    simp [CategoryTheory.eqToHom_refl]
  have hΦtrIso : ∀ {T X0 D0 : Scheme.{u}} (t : T ⟶ X0) {G : SchPseudofunctor.{u}}
      (β : G.obj ⟨op D0⟩) {a a' : X0 ⟶ D0} (h : a = a'),
      ((Cat.Hom.toNatIso (G.mapComp' a.op.toLoc t.op.toLoc
          (a.op.toLoc ≫ t.op.toLoc) rfl)).app β) ≪≫
        eqToIso (congrArg (fun q : X0 ⟶ D0 => (G.map t.op.toLoc).toFunctor.obj
          ((G.map q.op.toLoc).toFunctor.obj β)) h) =
      eqToIso (congrArg (fun q : X0 ⟶ D0 => (G.map (t ≫ q).op.toLoc).toFunctor.obj β)
        h) ≪≫
        ((Cat.Hom.toNatIso (G.mapComp' a'.op.toLoc t.op.toLoc
          (a'.op.toLoc ≫ t.op.toLoc) rfl)).app β) := by
    intro T X0 D0 t G β a a' h
    subst h
    exact (Iso.trans_refl
      ((Cat.Hom.toNatIso (G.mapComp' a.op.toLoc t.op.toLoc
        (a.op.toLoc ≫ t.op.toLoc) rfl)).app β)).trans
      (Iso.refl_trans
        ((Cat.Hom.toNatIso (G.mapComp' a.op.toLoc t.op.toLoc
          (a.op.toLoc ≫ t.op.toLoc) rfl)).app β)).symm
  have hΦtrIsoInv : ∀ {T X0 D0 : Scheme.{u}} (t : T ⟶ X0) {G : SchPseudofunctor.{u}}
      (β : G.obj ⟨op D0⟩) {a a' : X0 ⟶ D0} (h : a = a'),
      (eqToIso (congrArg (fun q : X0 ⟶ D0 => (G.map t.op.toLoc).toFunctor.obj
          ((G.map q.op.toLoc).toFunctor.obj β)) h)).symm ≪≫
        (((Cat.Hom.toNatIso (G.mapComp' a.op.toLoc t.op.toLoc
          (a.op.toLoc ≫ t.op.toLoc) rfl)).app β).symm) =
      (((Cat.Hom.toNatIso (G.mapComp' a'.op.toLoc t.op.toLoc
          (a'.op.toLoc ≫ t.op.toLoc) rfl)).app β).symm) ≪≫
        (eqToIso (congrArg (fun q : X0 ⟶ D0 => (G.map (t ≫ q).op.toLoc).toFunctor.obj β)
          h)).symm := by
    intro T X0 D0 t G β a a' h
    subst h
    exact (Iso.refl_trans
      (((Cat.Hom.toNatIso (G.mapComp' a.op.toLoc t.op.toLoc
        (a.op.toLoc ≫ t.op.toLoc) rfl)).app β).symm)).trans
      (Iso.trans_refl
        (((Cat.Hom.toNatIso (G.mapComp' a.op.toLoc t.op.toLoc
          (a.op.toLoc ≫ t.op.toLoc) rfl)).app β).symm)).symm
  have hΦtrIsoAssoc : ∀ {T X0 D0 : Scheme.{u}} (t : T ⟶ X0) {G : SchPseudofunctor.{u}}
      (β : G.obj ⟨op D0⟩) {a a' : X0 ⟶ D0} (h : a = a')
      {d : G.obj ⟨op T⟩}
      (α : (G.map t.op.toLoc).toFunctor.obj ((G.map a'.op.toLoc).toFunctor.obj β) ≅ d),
      ((Cat.Hom.toNatIso (G.mapComp' a.op.toLoc t.op.toLoc
          (a.op.toLoc ≫ t.op.toLoc) rfl)).app β) ≪≫
        eqToIso (congrArg (fun q : X0 ⟶ D0 => (G.map t.op.toLoc).toFunctor.obj
          ((G.map q.op.toLoc).toFunctor.obj β)) h) ≪≫ α =
      eqToIso (congrArg (fun q : X0 ⟶ D0 => (G.map (t ≫ q).op.toLoc).toFunctor.obj β)
        h) ≪≫
        ((Cat.Hom.toNatIso (G.mapComp' a'.op.toLoc t.op.toLoc
          (a'.op.toLoc ≫ t.op.toLoc) rfl)).app β) ≪≫ α := by
    intro T X0 D0 t G β a a' h d α
    erw [← Iso.trans_assoc, hΦtrIso t β h, Iso.trans_assoc]
    rfl
  have hΦtrIsoInvAssoc : ∀ {T X0 D0 : Scheme.{u}} (t : T ⟶ X0) {G : SchPseudofunctor.{u}}
      (β : G.obj ⟨op D0⟩) {a a' : X0 ⟶ D0} (h : a = a')
      {d : G.obj ⟨op T⟩}
      (α : (G.map (t ≫ a).op.toLoc).toFunctor.obj β ≅ d),
      (eqToIso (congrArg (fun q : X0 ⟶ D0 => (G.map t.op.toLoc).toFunctor.obj
          ((G.map q.op.toLoc).toFunctor.obj β)) h)).symm ≪≫
        (((Cat.Hom.toNatIso (G.mapComp' a.op.toLoc t.op.toLoc
          (a.op.toLoc ≫ t.op.toLoc) rfl)).app β).symm) ≪≫ α =
      (((Cat.Hom.toNatIso (G.mapComp' a'.op.toLoc t.op.toLoc
          (a'.op.toLoc ≫ t.op.toLoc) rfl)).app β).symm) ≪≫
        (eqToIso (congrArg (fun q : X0 ⟶ D0 => (G.map (t ≫ q).op.toLoc).toFunctor.obj β)
          h)).symm ≪≫ α := by
    intro T X0 D0 t G β a a' h d α
    erw [← Iso.trans_assoc, hΦtrIsoInv t β h, Iso.trans_assoc]
    rfl
  have hγTgen : ∀ {T X0 D0 : Scheme.{u}} (t : T ⟶ X0) (x : X0 ⟶ D0)
      (y0 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op D0⟩)
      (δS : (S.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.fst ≅
        (S.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.fst),
      ((eqToIso (hptobj (t ≫ x) y0.fst)).symm ≪≫
          StacksBridge.transpIso t
            (eqToIso (hptobj x y0.fst) ≪≫ δS ≪≫ (eqToIso (hptobj x y0.fst)).symm) ≪≫
          eqToIso (hptobj (t ≫ x) y0.fst)).hom =
        ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst) ≫
          (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map δS.hom ≫
          ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.fst) := by
    intro T X0 D0 t x y0 δS
    have hδpt : (eqToIso (hptobj x y0.fst) ≪≫ δS ≪≫
        (eqToIso (hptobj x y0.fst)).symm).hom =
        eqToHom (hptobj x y0.fst) ≫ δS.hom ≫ eqToHom (hptobj x y0.fst).symm := by
      rfl
    have hγThom : ((eqToIso (hptobj (t ≫ x) y0.fst)).symm ≪≫
        StacksBridge.transpIso t
          (eqToIso (hptobj x y0.fst) ≪≫ δS ≪≫ (eqToIso (hptobj x y0.fst)).symm) ≪≫
        eqToIso (hptobj (t ≫ x) y0.fst)).hom =
        eqToHom (hptobj (t ≫ x) y0.fst).symm ≫
          (StacksBridge.transpIso t
            (eqToIso (hptobj x y0.fst) ≪≫ δS ≪≫ (eqToIso (hptobj x y0.fst)).symm)).hom ≫
          eqToHom (hptobj (t ≫ x) y0.fst) := by
      rfl
    have hmapδpt : (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.mapIso
        (eqToIso (hptobj x y0.fst) ≪≫ δS ≪≫ (eqToIso (hptobj x y0.fst)).symm) =
        eqToIso (congrArg (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          (hptobj x y0.fst)) ≪≫
          (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.mapIso δS ≪≫
          (eqToIso (congrArg (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
            (hptobj x y0.fst))).symm := by
      apply Iso.ext
      show (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map
          (eqToIso (hptobj x y0.fst) ≪≫ δS ≪≫ (eqToIso (hptobj x y0.fst)).symm).hom =
        eqToHom (congrArg (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          (hptobj x y0.fst)) ≫
          (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map δS.hom ≫
          eqToHom (congrArg (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
            (hptobj x y0.fst)).symm
      rw [hδpt]
      erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    have hγTiso : ((eqToIso (hptobj (t ≫ x) y0.fst)).symm ≪≫
        StacksBridge.transpIso t
          (eqToIso (hptobj x y0.fst) ≪≫ δS ≪≫ (eqToIso (hptobj x y0.fst)).symm) ≪≫
        eqToIso (hptobj (t ≫ x) y0.fst)) =
        ((Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl)).app y0.fst) ≪≫
          (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.mapIso δS ≪≫
          (((Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl)).app y0.fst).symm) := by
      rw [StacksBridge.transpIso_eq]
      erw [happIso t x y0.fst, hmapδpt]
      show (eqToIso (hptobj (t ≫ x) y0.fst)).symm ≪≫
          ((eqToIso (hptobj_comp t x y0.fst) ≪≫
              ((Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapComp'
                (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
                  (op X0) (StacksBridge.mapObj x)).op.toLoc
                t.op.toLoc
                ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
                  (op X0) (StacksBridge.mapObj x)).op.toLoc ≫ t.op.toLoc)
                rfl)).app y0.fst) ≪≫
              (eqToIso (congrArg (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
                (hptobj' x y0.fst))).symm) ≪≫
            (eqToIso (congrArg (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
                (hptobj x y0.fst)) ≪≫
              (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.mapIso δS ≪≫
              (eqToIso (congrArg (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
                (hptobj x y0.fst))).symm) ≪≫
            ((eqToIso (congrArg (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
                (hptobj' x y0.fst)) ≪≫
              (((Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapComp'
                (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
                  (op X0) (StacksBridge.mapObj x)).op.toLoc
                t.op.toLoc
                ((CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D0)
                  (op X0) (StacksBridge.mapObj x)).op.toLoc ≫ t.op.toLoc)
                rfl)).app y0.fst).symm)) ≪≫
              (eqToIso (hptobj_comp t x y0.fst)).symm)) ≪≫
        eqToIso (hptobj (t ≫ x) y0.fst) =
        ((Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl)).app y0.fst) ≪≫
          (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.mapIso δS ≪≫
          (((Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl)).app y0.fst).symm)
      have eqSymm : ∀ {Y : Scheme.{u}} {a b : S.X.toSchPseudofunctor.obj ⟨op Y⟩} (p : a = b),
          (eqToIso p).symm = eqToIso p.symm := fun p => rfl
      simp only [Iso.trans_assoc, eqSymm]
      have eqTransAssoc : ∀ {Y : Scheme.{u}}
          {a b c d : S.X.toSchPseudofunctor.obj ⟨op Y⟩} (p : a = b) (q : b = c)
          (α : c ≅ d), eqToIso p ≪≫ eqToIso q ≪≫ α = eqToIso (p.trans q) ≪≫ α := by
        intro Y a b c d p q α
        rw [← Iso.trans_assoc, CategoryTheory.eqToIso_trans]
      erw [eqSymm (hptobj (t ≫ x) y0.fst), eqSymm (hptobj_comp t x y0.fst)]
      erw [Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc]
      refine Eq.trans (eqTransAssoc (hptobj (t ≫ x) y0.fst).symm
        (hptobj_comp t x y0.fst) _) ?_
      erw [Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc,
        eqTransAssoc, Iso.trans_assoc, eqTransAssoc, hΦtrIsoAssoc t y0.fst (hobjEquiv x),
        hΦtrIsoInvAssoc t y0.fst (hobjEquiv x), eqTransAssoc, eqTransAssoc]
      erw [CategoryTheory.eqToIso_trans, CategoryTheory.eqToIso_refl,
        Iso.refl_trans, Iso.trans_refl]
      exact rfl
      exact congrArg (fun s : X0 ⟶ D0 =>
        (S.X.toSchPseudofunctor.map (t ≫ s).op.toLoc).toFunctor.obj y0.fst)
        (hobjEquiv x).symm
    have hγT : ((eqToIso (hptobj (t ≫ x) y0.fst)).symm ≪≫
        StacksBridge.transpIso t
          (eqToIso (hptobj x y0.fst) ≪≫ δS ≪≫ (eqToIso (hptobj x y0.fst)).symm) ≪≫
        eqToIso (hptobj (t ≫ x) y0.fst)).hom =
        ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst) ≫
          (S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map δS.hom ≫
          ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.fst) := by
      rw [hγTiso]
      simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
      rfl
    exact hγT
  have keyFormula : ∀ {T X0 D0 : Scheme.{u}} (t : T ⟶ X0) (x : X0 ⟶ D0)
      (y0 : (TauCeti.Stack.twoFiberProduct.{u + 1, u} νproj.left pHom.left).obj ⟨op D0⟩)
      (δS : (S.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.fst ≅
        (S.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.fst),
      (νproj.left.app ⟨op T⟩).toFunctor.map
          ((eqToIso (hptobj (t ≫ x) y0.fst)).symm ≪≫
            StacksBridge.transpIso t
              (eqToIso (hptobj x y0.fst) ≪≫ δS ≪≫ (eqToIso (hptobj x y0.fst)).symm) ≪≫
            eqToIso (hptobj (t ≫ x) y0.fst)).hom ≫
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
          (t ≫ x).op).obj y0).iso).hom =
      (νproj.left.app ⟨op T⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst) ≫
        (νproj.left.naturality t.op.toLoc).hom.toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0).fst) ≫
        ((W.W.toStackOver X).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map
          ((νproj.left.app ⟨op X0⟩).toFunctor.map δS.hom ≫
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
              x.op).obj y0).iso).hom) ≫
        (pHom.left.naturality t.op.toLoc).inv.toNatTrans.app
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0).snd) ≫
        (pHom.left.app ⟨op T⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd) := by
    intro T X0 D0 t x y0 δS
    have hγT := hγTgen t x y0 δS
    have hnatForm : (νproj.left.app ⟨op T⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map δS.hom) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left t.op
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0))).hom =
        (νproj.left.naturality t.op.toLoc).hom.toNatTrans.app
          ((S.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.fst) ≫
          ((W.W.toStackOver X).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map
            ((νproj.left.app ⟨op X0⟩).toFunctor.map δS.hom ≫
              (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left x.op
                y0).hom) ≫
          (pHom.left.naturality t.op.toLoc).inv.toNatTrans.app
            (((schemeStack U).toSchPseudofunctor.map x.op.toLoc).toFunctor.obj
              y0.snd) := by
      conv_lhs =>
        simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom.{u + 1, u}]
        change
          (S.toOver.left.toSchPseudofunctor.map t.op.toLoc ≫
                (νproj.left.app ⟨op T⟩)).toFunctor.map δS.hom ≫
            (νproj.left.naturality t.op.toLoc).hom.toNatTrans.app
              ((S.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.fst) ≫
            ((ClosedSubstack.toStackOver X W.W).toOver.left.toSchPseudofunctor.map
                t.op.toLoc).toFunctor.map
              ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left x.op
                y0).hom) ≫
            (pHom.left.naturality t.op.toLoc).inv.toNatTrans.app
              (((schemeStack U).toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.snd)
      conv_rhs =>
        erw [Functor.map_comp]
      have hnat := (νproj.left.naturality t.op.toLoc).hom.toNatTrans.naturality δS.hom
      have htail := congrArg
          (fun z => z ≫
            ((ClosedSubstack.toStackOver X W.W).toOver.left.toSchPseudofunctor.map
                t.op.toLoc).toFunctor.map
              ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left x.op
                y0).hom) ≫
            (pHom.left.naturality t.op.toLoc).inv.toNatTrans.app
              (((schemeStack U).toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.snd))
          hnat
      erw [Category.assoc] at htail
      refine htail.trans ?_
      refine (Category.assoc _ _ _).trans ?_
      refine congrArg
        (fun z => (νproj.left.naturality t.op.toLoc).hom.toNatTrans.app
          ((S.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.fst) ≫ z) ?_
      refine (Category.assoc _ _ _).symm.trans ?_
      rfl
    have hmcw := TauCeti.Stack.twoFiberProduct.mapComp_w.{u + 1, u} νproj.left pHom.left
      x.op t.op (t ≫ x).op rfl y0
    have hMtq : (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left
          (t ≫ x).op y0).hom =
        (νproj.left.app ⟨op T⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst) ≫
          (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left t.op
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
              x.op).obj y0))).hom ≫
          (pHom.left.app ⟨op T⟩).toFunctor.map
            (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
              (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd) := by
      have hUid := CategoryTheory.Cat.Hom.hom_inv_id_toNatTrans_app
        ((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl) y0.snd
      have hUidMap : (pHom.left.app ⟨op T⟩).toFunctor.map
            (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
              (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.snd) ≫
          (pHom.left.app ⟨op T⟩).toFunctor.map
            (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
              (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd) = 𝟙 _ := by
        erw [← Functor.map_comp (pHom.left.app ⟨op T⟩).toFunctor
          (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.snd)
          (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd),
          hUid, (pHom.left.app ⟨op T⟩).toFunctor.map_id]
      symm
      erw [← Category.assoc
        ((νproj.left.app ⟨op T⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst))
        ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left t.op
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0))).hom)
        ((pHom.left.app ⟨op T⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd)),
        hmcw,
        Category.assoc
          ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left
            (t ≫ x).op y0)).hom
          ((pHom.left.app ⟨op T⟩).toFunctor.map
            (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
              (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.snd))
          ((pHom.left.app ⟨op T⟩).toFunctor.map
            (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
              (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd)),
        hUidMap, Category.comp_id]
    have hΦSinv : ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.fst) ≫
        ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst) = 𝟙 _ := by
      exact CategoryTheory.Cat.Hom.inv_hom_id_toNatTrans_app
        (S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc (t ≫ x).op.toLoc rfl) y0.fst
    erw [hγT]
    erw [Functor.map_comp (νproj.left.app ⟨op T⟩).toFunctor
      ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
        (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst)
      (((S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map δS.hom) ≫
        ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.fst)),
      Functor.map_comp (νproj.left.app ⟨op T⟩).toFunctor
        ((S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map δS.hom)
        ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.fst)]
    erw [TauCeti.Stack.twoFiberProduct.map_obj_iso.{u + 1, u}]
    erw [hMtq]
    erw [Category.assoc
      ((νproj.left.app ⟨op T⟩).toFunctor.map
        ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst))
      (((νproj.left.app ⟨op T⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map δS.hom)) ≫
        ((νproj.left.app ⟨op T⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.fst)))
      (((νproj.left.app ⟨op T⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst)) ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left t.op
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0))).hom ≫
        (pHom.left.app ⟨op T⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd)),
      Category.assoc
        ((νproj.left.app ⟨op T⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map δS.hom))
        ((νproj.left.app ⟨op T⟩).toFunctor.map
          ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.fst))
        (((νproj.left.app ⟨op T⟩).toFunctor.map
            ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
              (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst)) ≫
          (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left t.op
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
              x.op).obj y0))).hom ≫
          (pHom.left.app ⟨op T⟩).toFunctor.map
            (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
              (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd))]
    erw [← Category.assoc
      ((νproj.left.app ⟨op T⟩).toFunctor.map
        ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.fst))
      ((νproj.left.app ⟨op T⟩).toFunctor.map
        ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst))
      ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left t.op
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0))).hom ≫
        (pHom.left.app ⟨op T⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd))]
    erw [← Functor.map_comp (νproj.left.app ⟨op T⟩).toFunctor
      ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
        (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.fst)
      ((S.X.toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
        (t ≫ x).op.toLoc rfl).hom.toNatTrans.app y0.fst),
      hΦSinv, (νproj.left.app ⟨op T⟩).toFunctor.map_id, Category.id_comp]
    erw [← Category.assoc
      ((νproj.left.app ⟨op T⟩).toFunctor.map
        ((S.X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map δS.hom))
      ((TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left t.op
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} νproj.left pHom.left
            x.op).obj y0))).hom)
      ((pHom.left.app ⟨op T⟩).toFunctor.map
        (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd))]
    erw [hnatForm]
    erw [Category.assoc
      ((νproj.left.naturality t.op.toLoc).hom.toNatTrans.app
        ((S.X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.fst))
      ((((W.W.toStackOver X).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map
          (((νproj.left.app ⟨op X0⟩).toFunctor.map δS.hom) ≫
            (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left
              x.op y0).hom)) ≫
        (pHom.left.naturality t.op.toLoc).inv.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.snd))
      ((pHom.left.app ⟨op T⟩).toFunctor.map
        (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
          (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd)),
      Category.assoc
        (((W.W.toStackOver X).X.toSchPseudofunctor.map t.op.toLoc).toFunctor.map
          (((νproj.left.app ⟨op X0⟩).toFunctor.map δS.hom) ≫
            (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} νproj.left pHom.left
              x.op y0).hom))
        ((pHom.left.naturality t.op.toLoc).inv.toNatTrans.app
          (((schemeStack U).toSchPseudofunctor.map x.op.toLoc).toFunctor.obj y0.snd))
        ((pHom.left.app ⟨op T⟩).toFunctor.map
          (((schemeStack U).toSchPseudofunctor.mapComp' x.op.toLoc t.op.toLoc
            (t ≫ x).op.toLoc rfl).inv.toNatTrans.app y0.snd)),
]
    rfl
  have hγSdef : γS = (eqToIso (hptobj w y.fst)).symm ≪≫ γ ≪≫ eqToIso (hptobj w y.fst) := rfl
  exact atlasIdent_extend_tail X W U bU B hS h𝒳 S νproj pHom hBank y m φ hφfstIso hZ w γ
    hptobj γS hγSdef huniv keyFormula hγTgen

end HodgeAtoms.Stack.IntegralSubstack
