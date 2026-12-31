module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.relative_stack_diagonal
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

def hnatF_aux {W X : SchPseudofunctor.{u}} {f : W.StrongTrans X}
    {δ : W.StrongTrans (TauCeti.Stack.twoFiberProduct f f)} {T : Scheme.{u}}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans (TauCeti.Stack.twoFiberProduct f f)}
    {Sph : SchemePresheaf.{u}} {sA sB : yoneda.obj T ⟶ Sph}
    {θab : ∀ {Z : Scheme.{u}ᵒᵖ} (g : Z.unop ⟶ T),
      (f.app ⟨Z⟩).toFunctor.obj (((t.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f)).app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩) ≅
        (f.app ⟨Z⟩).toFunctor.obj (((t.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f)).app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩)}
    {μof : ∀ {Z : Scheme.{u}ᵒᵖ} (p : (pullback sB sA).obj Z),
      ((t.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f)).app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z p⟩⟩ ≅
        ((t.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f)).app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z p⟩⟩}
    {eAiso : ∀ {Z : Scheme.{u}ᵒᵖ} (w : W.obj ⟨Z⟩), ((δ.app ⟨Z⟩).toFunctor.obj w).fst ≅ w}
    {eBiso : ∀ {Z : Scheme.{u}ᵒᵖ} (w : W.obj ⟨Z⟩), ((δ.app ⟨Z⟩).toFunctor.obj w).snd ≅ w}
    (hθab : ∀ {Z : Scheme.{u}ᵒᵖ} (g : Z.unop ⟶ T),
      θab g = ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩).iso)
    (hμof : ∀ {Z : Scheme.{u}ᵒᵖ} (p : (pullback sB sA).obj Z),
      (f.app ⟨Z⟩).toFunctor.map (μof p).hom = (θab ((pullback.snd sB sA).app Z p)).hom)
    (hcompat_app : ∀ {Z : Scheme.{u}ᵒᵖ} (w : W.obj ⟨Z⟩),
      (f.app ⟨Z⟩).toFunctor.map (eAiso w).hom =
        ((δ.app ⟨Z⟩).toFunctor.obj w).iso.hom ≫ (f.app ⟨Z⟩).toFunctor.map (eBiso w).hom)
    (hunique : ∀ {Z : Scheme.{u}ᵒᵖ} (g : Z.unop ⟶ T)
      (μ₁ μ₂ : ((t.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f)).app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅ ((t.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f)).app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩),
      (f.app ⟨Z⟩).toFunctor.map μ₁.hom = (θab g).hom →
      (f.app ⟨Z⟩).toFunctor.map μ₂.hom = (θab g).hom → μ₁.hom = μ₂.hom)
    (thinδ : ∀ {Z : Scheme.{u}ᵒᵖ}
      {z₁ z₂ : CategoricalPullback (δ.app ⟨Z⟩).toFunctor (t.app ⟨Z⟩).toFunctor}
      (k l : z₁ ⟶ z₂), k = l)
    (hnatA' : ∀ {Z Z' : Scheme.{u}ᵒᵖ} (u : Z ⟶ Z') (x : W.obj ⟨Z⟩),
      (eAiso ((W.map u.toLoc).toFunctor.obj x)).hom =
        ((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f)).naturality u.toLoc).hom.toNatTrans.app x ≫
          (W.map u.toLoc).toFunctor.map ((eAiso x).hom))
    (hnatB' : ∀ {Z Z' : Scheme.{u}ᵒᵖ} (u : Z ⟶ Z') (x : W.obj ⟨Z⟩),
      (eBiso ((W.map u.toLoc).toFunctor.obj x)).hom =
        ((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f)).naturality u.toLoc).hom.toNatTrans.app x ≫
          (W.map u.toLoc).toFunctor.map ((eBiso x).hom))
    (hnatA : ∀ {Z' : Scheme.{u}ᵒᵖ} {x y : W.obj ⟨Z'⟩} (v : x ⟶ y),
      ((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f)).app ⟨Z'⟩).toFunctor.map v ≫
        (eAiso y).hom = (eAiso x).hom ≫ v)
    (hnatB : ∀ {Z' : Scheme.{u}ᵒᵖ} {x y : W.obj ⟨Z'⟩} (v : x ⟶ y),
      ((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f)).app ⟨Z'⟩).toFunctor.map v ≫
        (eBiso y).hom = (eBiso x).hom ≫ v) :
    let equivObj : ∀ {Z : Scheme.{u}ᵒᵖ} (p : (pullback sB sA).obj Z),
    CategoricalPullback (δ.app ⟨Z⟩).toFunctor (t.app ⟨Z⟩).toFunctor :=
  fun {Z} p => ⟨((t.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f)).app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z p⟩⟩,
    ⟨⟨(pullback.snd sB sA).app Z p⟩⟩,
    CategoricalPullback.mkIso (eAiso _) (eBiso _ ≪≫ μof p) (by
      rw [← hθab]
      change (f.app ⟨Z⟩).toFunctor.map (eAiso _).hom ≫
          (θab ((pullback.snd sB sA).app Z p)).hom =
        ((δ.app ⟨Z⟩).toFunctor.obj _).iso.hom ≫
          (f.app ⟨Z⟩).toFunctor.map ((eBiso _) ≪≫ μof p).hom
      simp only [Iso.trans_hom, CategoryTheory.Functor.map_comp]
      rw [← Category.assoc, ← hcompat_app, hμof p])⟩;
    let equivF : ∀ Z : Scheme.{u}ᵒᵖ,
    (Pseudofunctor.ofPresheaf.{u + 1} (pullback sB sA)).obj ⟨Z⟩ ⥤
      CategoricalPullback (δ.app ⟨Z⟩).toFunctor (t.app ⟨Z⟩).toFunctor :=
  fun Z => { obj := fun p => equivObj p.down.as
             map := fun {p p'} k => by
               have hpp : p = p' := by
                 apply ULift.ext
                 apply Discrete.ext
                 exact Discrete.eq_of_hom k
               subst hpp
               exact 𝟙 _
             map_id := fun p => thinδ _ _
             map_comp := fun f g => thinδ _ _ };
    ∀ {Z Z' : Scheme.{u}ᵒᵖ} (u : Z ⟶ Z'),
      ((Pseudofunctor.ofPresheaf.{u + 1} (pullback sB sA)).map u.toLoc).toFunctor ⋙ equivF Z' ≅
        equivF Z ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t u := by
  have hvcomp_inv : ∀ {F G H : SchPseudofunctor.{u}} (η : F.StrongTrans G)
      (θ : G.StrongTrans H) {Z Z' : Scheme.{u}ᵒᵖ} (v : Z ⟶ Z') (x : F.obj ⟨Z⟩),
      ((η.vcomp θ).naturality v.toLoc).inv.toNatTrans.app x =
        (θ.naturality v.toLoc).inv.toNatTrans.app ((η.app ⟨Z⟩).toFunctor.obj x) ≫
          (θ.app ⟨Z'⟩).toFunctor.map
            ((η.naturality v.toLoc).inv.toNatTrans.app x) := by
    intro F G H η θ Z Z' v x
    change ((((𝟙 _ ≫ (θ.naturality v.toLoc).inv.toNatTrans.app
        ((η.app ⟨Z⟩).toFunctor.obj x)) ≫ 𝟙 _) ≫
        (θ.app ⟨Z'⟩).toFunctor.map
          ((η.naturality v.toLoc).inv.toNatTrans.app x)) ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have hvcomp_hom : ∀ {F G H : SchPseudofunctor.{u}} (η : F.StrongTrans G)
      (θ : G.StrongTrans H) {Z Z' : Scheme.{u}ᵒᵖ} (v : Z ⟶ Z') (x : F.obj ⟨Z⟩),
      ((η.vcomp θ).naturality v.toLoc).hom.toNatTrans.app x =
        (θ.app ⟨Z'⟩).toFunctor.map ((η.naturality v.toLoc).hom.toNatTrans.app x) ≫
          (θ.naturality v.toLoc).hom.toNatTrans.app ((η.app ⟨Z⟩).toFunctor.obj x) := by
    intro F G H η θ Z Z' v x
    change (𝟙 _ ≫ (θ.app ⟨Z'⟩).toFunctor.map
        ((η.naturality v.toLoc).hom.toNatTrans.app x) ≫
        𝟙 _ ≫ (θ.naturality v.toLoc).hom.toNatTrans.app
          ((η.app ⟨Z⟩).toFunctor.obj x) ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have hnat_hom_inv : ∀ {F G : SchPseudofunctor.{u}} (η : F.StrongTrans G)
      {Z Z' : Scheme.{u}ᵒᵖ} (v : Z ⟶ Z') (x : F.obj ⟨Z⟩),
      (η.naturality v.toLoc).hom.toNatTrans.app x ≫
        (η.naturality v.toLoc).inv.toNatTrans.app x = 𝟙 _ := by
    intro F G η Z Z' v x
    exact Cat.Hom.hom_inv_id_toNatTrans_app (η.naturality v.toLoc) x
  have hnat_inv_hom : ∀ {F G : SchPseudofunctor.{u}} (η : F.StrongTrans G)
      {Z Z' : Scheme.{u}ᵒᵖ} (v : Z ⟶ Z') (x : F.obj ⟨Z⟩),
      (η.naturality v.toLoc).inv.toNatTrans.app x ≫
        (η.naturality v.toLoc).hom.toNatTrans.app x = 𝟙 _ := by
    intro F G η Z Z' v x
    exact Cat.Hom.inv_hom_id_toNatTrans_app (η.naturality v.toLoc) x
  let a : (schemeStack T).toSchPseudofunctor.StrongTrans W :=
    t.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)
  let b : (schemeStack T).toSchPseudofunctor.StrongTrans W :=
    t.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)
  intro equivObj equivF Z Z' u
  refine NatIso.ofComponents (fun p => ?_) (fun {p p'} k => thinδ _ _)
  let q := p.down.as
  have hsndmap : (pullback.snd sB sA).app Z' ((pullback sB sA).map u q) =
      u.unop ≫ (pullback.snd sB sA).app Z q :=
    ConcreteCategory.congr_hom ((pullback.snd sB sA).naturality u) q
  let fstiso : (equivObj ((pullback sB sA).map u q)).fst ≅
      (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t u).obj (equivObj q)).fst) :=
    eqToIso (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap) ≪≫
      (Cat.Hom.toNatIso (a.naturality u.toLoc)).app
        ⟨⟨(pullback.snd sB sA).app Z q⟩⟩
  refine CategoricalPullback.mkIso fstiso (eqToIso (by
    apply ULift.ext
    apply Discrete.ext
    exact hsndmap)) ?_
  apply CategoricalPullback.hom_ext
  · change ((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z'⟩).toFunctor.map
          fstiso.hom ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} δ t u (equivObj q)).hom.fst =
      (eAiso ((a.app ⟨Z'⟩).toFunctor.obj
          ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩)).hom ≫
        (a.app ⟨Z'⟩).toFunctor.map
          (eqToIso (by
            apply ULift.ext
            apply Discrete.ext
            exact hsndmap)).hom
    have hfstiso : fstiso.hom =
        eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap) ≫
          (a.naturality u.toLoc).hom.toNatTrans.app
            ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ := rfl
    rw [hfstiso]
    simp [equivObj, CategoricalPullback.mkIso_hom_fst]
    have hmkeq : ((equivObj q).iso.hom).fst =
        (eAiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom := rfl
    erw [hmkeq,
      CategoryTheory.Functor.map_comp
        (((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z'⟩).toFunctor)
        (eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap))
        ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)]
    have hineq : ((t.naturality u.toLoc).inv.toNatTrans.app
          ⟨⟨(pullback.snd sB sA).app Z q⟩⟩).fst =
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
          ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
          (a.naturality u.toLoc).inv.toNatTrans.app
            ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ := by
      have key : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
            ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
            (a.naturality u.toLoc).inv.toNatTrans.app
              ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ =
          ((t.naturality u.toLoc).inv.toNatTrans.app
            ⟨⟨(pullback.snd sB sA).app Z q⟩⟩).fst := by
        have hvi : (a.naturality u.toLoc).inv.toNatTrans.app
              ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ =
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality
                u.toLoc).inv.toNatTrans.app
              ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
              ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).app ⟨Z'⟩).toFunctor.map
                ((t.naturality u.toLoc).inv.toNatTrans.app
                  ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) :=
hvcomp_inv t (TauCeti.Stack.twoFiberProduct.fst f f) u
            ⟨⟨(pullback.snd sB sA).app Z q⟩⟩
        erw [hvi,
          ← Category.assoc
            (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
              ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))
            (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality u.toLoc).inv.toNatTrans.app
              ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))
            (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).app ⟨Z'⟩).toFunctor.map
              ((t.naturality u.toLoc).inv.toNatTrans.app
                ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)),
          hnat_hom_inv (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f) u
            ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩),
          Category.id_comp]
        rfl
      exact key.symm
    have hnatfst : (W.map u.toLoc).toFunctor.map
          (eAiso ((a.app ⟨Z⟩).toFunctor.obj
            ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom ≫
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
            ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) =
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
            ((δ.app ⟨Z⟩).toFunctor.obj
              ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) ≫
          (W.map u.toLoc).toFunctor.map
            (eAiso ((a.app ⟨Z⟩).toFunctor.obj
              ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom := by
      have h := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality
          u.toLoc).hom.toNatTrans.naturality (equivObj q).iso.hom
      change (W.map u.toLoc).toFunctor.map
            (eAiso ((a.app ⟨Z⟩).toFunctor.obj
              ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom ≫
            ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
              ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) =
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
              ((δ.app ⟨Z⟩).toFunctor.obj
                ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) ≫
            (W.map u.toLoc).toFunctor.map
              (eAiso ((a.app ⟨Z⟩).toFunctor.obj
                ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom at h
      exact h
    have hδfst : ((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).naturality
          u.toLoc).hom.toNatTrans.app
          ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) =
        ((δ.naturality u.toLoc).hom.toNatTrans.app
            ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).fst ≫
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
            ((δ.app ⟨Z⟩).toFunctor.obj
              ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) :=
      hvcomp_hom δ _ u _
    have hnatA_fstiso : ((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z'⟩).toFunctor.map
          fstiso.hom ≫
          (eAiso ((W.map u.toLoc).toFunctor.obj
            ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))).hom =
        (eAiso ((a.app ⟨Z'⟩).toFunctor.obj
          ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩)).hom ≫ fstiso.hom :=
      hnatA fstiso.hom
    have hstep : ((((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z'⟩).toFunctor.map
          (eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap))) ≫
        (((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z'⟩).toFunctor.map
          ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))) ≫
        (eAiso ((W.map u.toLoc).toFunctor.obj
          ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))).hom =
      (eAiso ((a.app ⟨Z'⟩).toFunctor.obj
        ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩)).hom ≫ fstiso.hom := by
      erw [← CategoryTheory.Functor.map_comp, ← hfstiso]
      exact hnatA_fstiso
    rw [hineq]
    erw [← Category.assoc ((W.map u.toLoc).toFunctor.map
          (eAiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom)
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
          ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))
        ((a.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)]
    erw [hnatfst]
    erw [Category.assoc (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
          ((δ.app ⟨Z⟩).toFunctor.obj
            ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)))
        ((W.map u.toLoc).toFunctor.map
          (eAiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom)
        ((a.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)]
    erw [← Category.assoc (((δ.naturality u.toLoc).hom.toNatTrans.app
            ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).fst)
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
          ((δ.app ⟨Z⟩).toFunctor.obj
            ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)))
        (((W.map u.toLoc).toFunctor.map
          (eAiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom) ≫
          ((a.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))]
    erw [← hδfst]
    erw [← Category.assoc (((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).naturality
            u.toLoc).hom.toNatTrans.app
            ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))
        ((W.map u.toLoc).toFunctor.map
          (eAiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom)
        ((a.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)]
    erw [← hnatA' u ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)]
    erw [
      ← Category.assoc ((((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z'⟩).toFunctor.map
            (eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap))) ≫
          (((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z'⟩).toFunctor.map
            ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)))
        ((eAiso ((W.map u.toLoc).toFunctor.obj
          ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))).hom)
        ((a.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩),
      hstep, hfstiso,
      Category.assoc ((eAiso ((a.app ⟨Z'⟩).toFunctor.obj
          ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩)).hom)
        (eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap) ≫
          ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))
        ((a.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩),
      Category.assoc (eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap))
        ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)
        ((a.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩),
      hnat_hom_inv a u _, Category.comp_id]
    exact congrArg (fun m => (eAiso ((a.app ⟨Z'⟩).toFunctor.obj
          ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩)).hom ≫ m)
      (eqToHom_map ((a.app ⟨Z'⟩).toFunctor)
        (X := ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩)
        (Y := ⟨⟨u.unop ≫ (pullback.snd sB sA).app Z q⟩⟩)
        (by apply ULift.ext; apply Discrete.ext; exact hsndmap)).symm
  · change ((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).app ⟨Z'⟩).toFunctor.map
          fstiso.hom ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} δ t u (equivObj q)).hom.snd =
      ((eBiso ((a.app ⟨Z'⟩).toFunctor.obj
          ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩)).hom ≫
        (μof ((pullback sB sA).map u q)).hom) ≫
        (b.app ⟨Z'⟩).toFunctor.map
          (eqToIso (by
            apply ULift.ext
            apply Discrete.ext
            exact hsndmap)).hom
    have hsndiso_eq : ((equivObj q).iso.hom).snd =
        (eBiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom ≫ (μof q).hom := rfl
    have hfstiso_snd : fstiso.hom = eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap) ≫ (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ := rfl
    rw [hfstiso_snd]
    simp [TauCeti.Stack.twoFiberProduct.mapIso_hom, equivObj, CategoricalPullback.mkIso_hom_snd]
    erw [hsndiso_eq,
      CategoryTheory.Functor.map_comp
        (((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).app ⟨Z'⟩).toFunctor)
        (eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)) ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)]
    have hineq_snd : ((t.naturality u.toLoc).inv.toNatTrans.app
          ⟨⟨(pullback.snd sB sA).app Z q⟩⟩).snd =
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
          ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
          (b.naturality u.toLoc).inv.toNatTrans.app
            ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ := by
      have key : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
            ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
            (b.naturality u.toLoc).inv.toNatTrans.app
              ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ =
          ((t.naturality u.toLoc).inv.toNatTrans.app
            ⟨⟨(pullback.snd sB sA).app Z q⟩⟩).snd := by
        have hvi : (b.naturality u.toLoc).inv.toNatTrans.app
              ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ =
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality
                u.toLoc).inv.toNatTrans.app
              ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
              ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).app ⟨Z'⟩).toFunctor.map
                ((t.naturality u.toLoc).inv.toNatTrans.app
                  ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) :=
hvcomp_inv t (TauCeti.Stack.twoFiberProduct.snd f f) u
            ⟨⟨(pullback.snd sB sA).app Z q⟩⟩
        erw [hvi,
          ← Category.assoc
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
              ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality u.toLoc).inv.toNatTrans.app
              ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))
            (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).app ⟨Z'⟩).toFunctor.map
              ((t.naturality u.toLoc).inv.toNatTrans.app
                ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)),
          hnat_hom_inv (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f) u
            ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩),
          Category.id_comp]
        rfl
      exact key.symm
    have hnatfst_snd : (W.map u.toLoc).toFunctor.map ((eBiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom ≫ (μof q).hom) ≫
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
            ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) =
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
            ((δ.app ⟨Z⟩).toFunctor.obj
              ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) ≫
          (W.map u.toLoc).toFunctor.map ((eBiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom ≫ (μof q).hom) := by
      have h := ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality
          u.toLoc).hom.toNatTrans.naturality (equivObj q).iso.hom
      change (W.map u.toLoc).toFunctor.map ((eBiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom ≫ (μof q).hom) ≫
            ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
              ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) =
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
              ((δ.app ⟨Z⟩).toFunctor.obj
                ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) ≫
            (W.map u.toLoc).toFunctor.map ((eBiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom ≫ (μof q).hom) at h
      exact h
    have hδfst_snd : ((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).naturality
          u.toLoc).hom.toNatTrans.app
          ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) =
        ((δ.naturality u.toLoc).hom.toNatTrans.app
            ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).snd ≫
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app
            ((δ.app ⟨Z⟩).toFunctor.obj
              ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) :=
      hvcomp_hom δ _ u _
    have hnatB_fstiso : ((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).app ⟨Z'⟩).toFunctor.map
          fstiso.hom ≫
          (eBiso ((W.map u.toLoc).toFunctor.obj
            ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))).hom =
        (eBiso ((a.app ⟨Z'⟩).toFunctor.obj
          ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩)).hom ≫ fstiso.hom :=
      hnatB fstiso.hom
    have hstep_snd : ((((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).app ⟨Z'⟩).toFunctor.map
          (eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap))) ≫
        (((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).app ⟨Z'⟩).toFunctor.map
          ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))) ≫
        (eBiso ((W.map u.toLoc).toFunctor.obj
          ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))).hom =
      (eBiso ((a.app ⟨Z'⟩).toFunctor.obj
        ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩)).hom ≫ fstiso.hom := by
      erw [← CategoryTheory.Functor.map_comp, ← hfstiso_snd]
      exact hnatB_fstiso
    have ht := ((t.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩).w
    have hfst2 : ((t.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩).fst =
        (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ := by
      change _ = ((t.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).naturality
        u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩
      erw [hvcomp_hom]
      change _ = ((t.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩).fst ≫ 𝟙 _
      rw [Category.comp_id]
    have hsnd2 : ((t.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩).snd =
        (b.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ := by
      change _ = ((t.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).naturality
        u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩
      erw [hvcomp_hom]
      change _ = ((t.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩).snd ≫ 𝟙 _
      rw [Category.comp_id]
    rw [hfst2, hsnd2] at ht
    have ht' : (f.app ⟨Z'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
          ((f.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
            (X.map u.toLoc).toFunctor.map (θab ((pullback.snd sB sA).app Z q)).hom ≫
            (f.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) =
        (θab (u.unop ≫ (pullback.snd sB sA).app Z q)).hom ≫ (f.app ⟨Z'⟩).toFunctor.map ((b.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) := by
      simp only [CategoryTheory.Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj, TauCeti.Stack.twoFiberProduct.map_obj_iso,
        TauCeti.Stack.twoFiberProduct.mapIso_hom, CategoryTheory.Functor.mapIso_hom] at ht
      erw [← hθab] at ht
      change (f.app ⟨Z'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
          (((TauCeti.Stack.twoFiberProduct f f).map u.toLoc).toFunctor.obj
            ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).iso.hom = _ at ht
      have hmapiso : ((((TauCeti.Stack.twoFiberProduct.{u + 1, u} f f).map u.toLoc).toFunctor.obj
            ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).iso.hom :
          (f.app ⟨Z'⟩).toFunctor.obj ((W.map u.toLoc).toFunctor.obj ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) ⟶ (f.app ⟨Z'⟩).toFunctor.obj ((W.map u.toLoc).toFunctor.obj ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))) =
          (f.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
            (X.map u.toLoc).toFunctor.map (θab ((pullback.snd sB sA).app Z q)).hom ≫
            (f.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) := by
        rw [TauCeti.Stack.twoFiberProduct.map_obj_iso']
        erw [TauCeti.Stack.twoFiberProduct.mapIso_hom, ← hθab] <;> rfl
      rw [hmapiso] at ht
      exact ht
    have ht'' : (θab (u.unop ≫ (pullback.snd sB sA).app Z q)).hom =
        (f.app ⟨Z'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
          ((f.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
            (X.map u.toLoc).toFunctor.map (θab ((pullback.snd sB sA).app Z q)).hom ≫
            (f.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) ≫
          (f.app ⟨Z'⟩).toFunctor.map ((b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) := by
      have step1 : (θab (u.unop ≫ (pullback.snd sB sA).app Z q)).hom =
          (θab (u.unop ≫ (pullback.snd sB sA).app Z q)).hom ≫
            ((f.app ⟨Z'⟩).toFunctor.map ((b.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
              (f.app ⟨Z'⟩).toFunctor.map ((b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) := by
        erw [← CategoryTheory.Functor.map_comp, hnat_hom_inv,
          CategoryTheory.Functor.map_id, Category.comp_id]
      rw [step1]
      erw [← Category.assoc, ← ht', Category.assoc]
      rfl
    have hfμ : (f.app ⟨Z'⟩).toFunctor.map ((W.map u.toLoc).toFunctor.map (μof q).hom) =
        (f.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
          (X.map u.toLoc).toFunctor.map (θab ((pullback.snd sB sA).app Z q)).hom ≫
          (f.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) := by
      have hfnat := (f.naturality u.toLoc).hom.toNatTrans.naturality (μof q).hom
      change (f.app ⟨Z'⟩).toFunctor.map ((W.map u.toLoc).toFunctor.map (μof q).hom) ≫
          (f.naturality u.toLoc).hom.toNatTrans.app ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) =
        (f.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
          (X.map u.toLoc).toFunctor.map ((f.app ⟨Z⟩).toFunctor.map (μof q).hom) at hfnat
      rw [hμof q] at hfnat
      calc (f.app ⟨Z'⟩).toFunctor.map ((W.map u.toLoc).toFunctor.map (μof q).hom)
          = ((f.app ⟨Z'⟩).toFunctor.map ((W.map u.toLoc).toFunctor.map (μof q).hom) ≫
              (f.naturality u.toLoc).hom.toNatTrans.app ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) ≫
            (f.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) := by
            erw [Category.assoc, hnat_hom_inv f u ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩), Category.comp_id]
        _ = ((f.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
              (X.map u.toLoc).toFunctor.map (θab ((pullback.snd sB sA).app Z q)).hom) ≫
            (f.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) := by rw [hfnat]
        _ = (f.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫
              (X.map u.toLoc).toFunctor.map (θab ((pullback.snd sB sA).app Z q)).hom ≫
              (f.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) := Category.assoc _ _ _
    have hμmid : (f.app ⟨Z'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫ (f.app ⟨Z'⟩).toFunctor.map ((W.map u.toLoc).toFunctor.map (μof q).hom) ≫ (f.app ⟨Z'⟩).toFunctor.map ((b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) = (θab (u.unop ≫ (pullback.snd sB sA).app Z q)).hom := by
      rw [hfμ]
      erw [← ht'']
    have hθconj' : (θab ((pullback.snd sB sA).app Z' ((pullback sB sA).map u q))).hom =
        eqToHom (congrArg (f.app ⟨Z'⟩).toFunctor.obj (congrArg CategoricalPullback.fst (congrArg (fun x => (t.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap))) ≫ (θab (u.unop ≫ (pullback.snd sB sA).app Z q)).hom ≫ eqToHom (congrArg (f.app ⟨Z'⟩).toFunctor.obj (congrArg CategoricalPullback.snd (congrArg (fun x => (t.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)).symm) := by
      rw [hθab ((pullback.snd sB sA).app Z' ((pullback sB sA).map u q)), hθab (u.unop ≫ (pullback.snd sB sA).app Z q)]
      have he := (eqToHom (congrArg (fun x => (t.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)).w
      have heq_fst : ∀ {x y : CategoricalPullback (f.app ⟨Z'⟩).toFunctor (f.app ⟨Z'⟩).toFunctor} (h : x = y),
          (eqToHom h).fst = eqToHom (congrArg CategoricalPullback.fst h) := fun h => by subst h; rfl
      have heq_snd : ∀ {x y : CategoricalPullback (f.app ⟨Z'⟩).toFunctor (f.app ⟨Z'⟩).toFunctor} (h : x = y),
          (eqToHom h).snd = eqToHom (congrArg CategoricalPullback.snd h) := fun h => by subst h; rfl
      erw [heq_fst, heq_snd] at he
      simp only [eqToHom_map] at he
      calc (((t.app ⟨Z'⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩).iso).hom
          = ((((t.app ⟨Z'⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩).iso).hom ≫ eqToHom (congrArg (f.app ⟨Z'⟩).toFunctor.obj (congrArg CategoricalPullback.snd (congrArg (fun x => (t.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)))) ≫ eqToHom (congrArg (f.app ⟨Z'⟩).toFunctor.obj (congrArg CategoricalPullback.snd (congrArg (fun x => (t.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)).symm) := by
            erw [Category.assoc (((t.app ⟨Z'⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩).iso).hom (eqToHom (congrArg (f.app ⟨Z'⟩).toFunctor.obj (congrArg CategoricalPullback.snd (congrArg (fun x => (t.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)))) (eqToHom (congrArg (f.app ⟨Z'⟩).toFunctor.obj (congrArg CategoricalPullback.snd (congrArg (fun x => (t.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)).symm)),
              Iso.hom_inv_id (eqToIso (congrArg (f.app ⟨Z'⟩).toFunctor.obj (congrArg CategoricalPullback.snd (congrArg (fun x => (t.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)))), Category.comp_id]
        _ = eqToHom (congrArg (f.app ⟨Z'⟩).toFunctor.obj (congrArg CategoricalPullback.fst (congrArg (fun x => (t.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap))) ≫ (((t.app ⟨Z'⟩).toFunctor.obj ⟨⟨u.unop ≫ (pullback.snd sB sA).app Z q⟩⟩).iso).hom ≫ eqToHom (congrArg (f.app ⟨Z'⟩).toFunctor.obj (congrArg CategoricalPullback.snd (congrArg (fun x => (t.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)).symm) := by
            erw [← he, Category.assoc]
    let μcand : ((a.app ⟨Z'⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩) ≅ ((b.app ⟨Z'⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩) :=
      eqToIso (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap) ≪≫
        (Cat.Hom.toNatIso (a.naturality u.toLoc)).app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ ≪≫
        ((W.map u.toLoc).toFunctor.mapIso (μof q)) ≪≫
        ((Cat.Hom.toNatIso (b.naturality u.toLoc)).app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩).symm ≪≫
        (eqToIso (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)).symm
    have hμcand_hom : μcand.hom =
        eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap) ≫ (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ ≫ (W.map u.toLoc).toFunctor.map (μof q).hom ≫ (b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ ≫ eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap).symm := rfl
    have hfμcand : (f.app ⟨Z'⟩).toFunctor.map μcand.hom = (θab ((pullback.snd sB sA).app Z' ((pullback sB sA).map u q))).hom := by
      calc (f.app ⟨Z'⟩).toFunctor.map μcand.hom
          = eqToHom (congrArg (f.app ⟨Z'⟩).toFunctor.obj (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)) ≫ (θab (u.unop ≫ (pullback.snd sB sA).app Z q)).hom ≫ eqToHom (congrArg (f.app ⟨Z'⟩).toFunctor.obj (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap).symm) := by
            rw [hμcand_hom]
            erw [CategoryTheory.Functor.map_comp (f.app ⟨Z'⟩).toFunctor (eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)) ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ ≫ (W.map u.toLoc).toFunctor.map (μof q).hom ≫ (b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ ≫ eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap).symm),
              CategoryTheory.Functor.map_comp (f.app ⟨Z'⟩).toFunctor ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ((W.map u.toLoc).toFunctor.map (μof q).hom ≫ (b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ ≫ eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap).symm),
              CategoryTheory.Functor.map_comp (f.app ⟨Z'⟩).toFunctor ((W.map u.toLoc).toFunctor.map (μof q).hom) ((b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ ≫ eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap).symm),
              CategoryTheory.Functor.map_comp (f.app ⟨Z'⟩).toFunctor ((b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) (eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap).symm),
              eqToHom_map, eqToHom_map,
              ← Category.assoc ((f.app ⟨Z'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) ((f.app ⟨Z'⟩).toFunctor.map ((W.map u.toLoc).toFunctor.map (μof q).hom)) ((f.app ⟨Z'⟩).toFunctor.map ((b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫ eqToHom (congrArg (f.app ⟨Z'⟩).toFunctor.obj (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap).symm)),
              ← Category.assoc ((f.app ⟨Z'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ≫ (f.app ⟨Z'⟩).toFunctor.map ((W.map u.toLoc).toFunctor.map (μof q).hom)) ((f.app ⟨Z'⟩).toFunctor.map ((b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) (eqToHom (congrArg (f.app ⟨Z'⟩).toFunctor.obj (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap).symm)),
              Category.assoc ((f.app ⟨Z'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) ((f.app ⟨Z'⟩).toFunctor.map ((W.map u.toLoc).toFunctor.map (μof q).hom)) ((f.app ⟨Z'⟩).toFunctor.map ((b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)), hμmid] <;> rfl
        _ = (θab ((pullback.snd sB sA).app Z' ((pullback sB sA).map u q))).hom := by
            exact hθconj'.symm
    have hμeq_hom : μcand.hom = (μof ((pullback sB sA).map u q)).hom :=
      hunique ((pullback.snd sB sA).app Z' ((pullback sB sA).map u q)) μcand (μof ((pullback sB sA).map u q)) hfμcand (hμof _)
    have hμeq2 : eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap) ≫ (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ ≫ (W.map u.toLoc).toFunctor.map (μof q).hom ≫ (b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ =
        (μof ((pullback sB sA).map u q)).hom ≫ eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap) := by
      have step1 : eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap) ≫ (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ ≫ (W.map u.toLoc).toFunctor.map (μof q).hom ≫ (b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ =
          μcand.hom ≫ eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap) := by
            rw [hμcand_hom]
            simp only [Category.assoc, eqToHom_trans]
            erw [Category.assoc ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ((W.map u.toLoc).toFunctor.map (μof q).hom ≫ (b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ ≫ eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap).symm) (eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)),
              Category.assoc ((W.map u.toLoc).toFunctor.map (μof q).hom) ((b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩ ≫ eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap).symm) (eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)),
              Category.assoc ((b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) (eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap).symm) (eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)),
              Iso.inv_hom_id (eqToIso (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)),
              Category.comp_id]
            rfl

      have step2 : μcand.hom ≫ eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap) =
          (μof ((pullback sB sA).map u q)).hom ≫ eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap) := by
        rw [hμeq_hom]
      exact step1.trans step2
    have hbmap : (b.app ⟨Z'⟩).toFunctor.map
          (eqToIso (by apply ULift.ext; apply Discrete.ext; exact hsndmap)).hom =
        eqToHom (congrArg (fun x => (b.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap) :=
      eqToHom_map ((b.app ⟨Z'⟩).toFunctor)
        (X := ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩)
        (Y := ⟨⟨u.unop ≫ (pullback.snd sB sA).app Z q⟩⟩)
        (by apply ULift.ext; apply Discrete.ext; exact hsndmap)
    rw [hineq_snd]
    erw [← Category.assoc ((W.map u.toLoc).toFunctor.map ((eBiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom ≫ (μof q).hom)) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) ((b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)]
    erw [hnatfst_snd]
    erw [Category.assoc (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app ((δ.app ⟨Z⟩).toFunctor.obj ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))) ((W.map u.toLoc).toFunctor.map ((eBiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom ≫ (μof q).hom)) ((b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)]
    erw [← Category.assoc (((δ.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).snd) (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f).naturality u.toLoc).hom.toNatTrans.app ((δ.app ⟨Z⟩).toFunctor.obj ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))) ((W.map u.toLoc).toFunctor.map ((eBiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom ≫ (μof q).hom) ≫ (b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)]
    erw [← hδfst_snd]
    erw [CategoryTheory.Functor.map_comp (W.map u.toLoc).toFunctor ((eBiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom) ((μof q).hom)]
    erw [Category.assoc ((W.map u.toLoc).toFunctor.map (eBiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom) ((W.map u.toLoc).toFunctor.map (μof q).hom) ((b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)]
    erw [← Category.assoc (((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) ((W.map u.toLoc).toFunctor.map (eBiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)).hom) ((W.map u.toLoc).toFunctor.map (μof q).hom ≫ (b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)]
    erw [← hnatB' u ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)]
    erw [← Category.assoc (((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).app ⟨Z'⟩).toFunctor.map (eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)) ≫ ((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).app ⟨Z'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)) ((eBiso ((W.map u.toLoc).toFunctor.obj ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z q⟩⟩))).hom) ((W.map u.toLoc).toFunctor.map (μof q).hom ≫ (b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩), hstep_snd,
      Category.assoc ((eBiso ((a.app ⟨Z'⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩)).hom) (fstiso.hom) ((W.map u.toLoc).toFunctor.map (μof q).hom ≫ (b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩), hfstiso_snd,
      Category.assoc (eqToHom (congrArg (fun x => (a.app ⟨Z'⟩).toFunctor.obj ⟨⟨x⟩⟩) hsndmap)) ((a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩) ((W.map u.toLoc).toFunctor.map (μof q).hom ≫ (b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨(pullback.snd sB sA).app Z q⟩⟩)]
    erw [hbmap]
    exact congrArg (fun m => (eBiso ((a.app ⟨Z'⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z' ((pullback sB sA).map u q)⟩⟩)).hom ≫ m) hμeq2



/-- The relative diagonal of a representable étale morphism of stacks in groupoids is
representable étale: it is a section of the first projection `W ×_X W ⟶ W`, which is
representable étale by base change (Stacks Project, the relative diagonal criterion;
the pullback of the diagonal along any scheme point is an open locus of the étale
representing space via the first projection). -/
@[blueprint "def.stack_layer.users.dm_stacks.relative_diagonal_rep_etale"]
theorem isRepresentableEtale_relativeStackDiagonal {W X : SchPseudofunctor.{u}}
    {f : W.StrongTrans X} (hf : IsRepresentableWith (HoldsViaSome @Etale) f) :
    IsRepresentableWith (HoldsViaSome @Etale) (relativeStackDiagonal.{u, u + 1} f) := by
  set δ := relativeStackDiagonal.{u, u + 1} f with hδdef
  obtain ⟨eA, eB, hecompat⟩ := Classical.choose_spec
    ((twoFibreProduct_universal.{u, u + 1} f f W).1 (𝟙 _) (𝟙 _) (Iso.refl _))
  simp only [Iso.refl_hom, Category.comp_id] at hecompat
  obtain ⟨hW, hX, ht⟩ := (isRepresentableWith_iff _).mp hf
  refine (isRepresentableWith_iff _).mpr ⟨hW, ?_, fun T t => ?_⟩
  · intro S
    apply twoFibreProduct_isGroupoid
    · exact fun S => hW S
    · exact fun S => hW S
  · -- The two projections of the test point, and a representation of `f` along the first.
    let a := t.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)
    let b := t.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)
    obtain ⟨R, hR⟩ := ht T (a.vcomp f)
    -- Component isomorphisms of `δ ≫ fst ≅ 𝟙` and `δ ≫ snd ≅ 𝟙`.
    let eAiso : ∀ {Z : Scheme.{u}ᵒᵖ} (w : W.obj ⟨Z⟩),
        ((δ.app ⟨Z⟩).toFunctor.obj w).fst ≅ w := by
      intro Z w
      exact { hom := (eA.hom.as.app ⟨Z⟩).toNatTrans.app w
              inv := (eA.inv.as.app ⟨Z⟩).toNatTrans.app w
              hom_inv_id := congrArg (fun τ => (τ.as.app ⟨Z⟩).toNatTrans.app w)
                eA.hom_inv_id
              inv_hom_id := congrArg (fun τ => (τ.as.app ⟨Z⟩).toNatTrans.app w)
                eA.inv_hom_id }
    let eBiso : ∀ {Z : Scheme.{u}ᵒᵖ} (w : W.obj ⟨Z⟩),
        ((δ.app ⟨Z⟩).toFunctor.obj w).snd ≅ w := by
      intro Z w
      exact { hom := (eB.hom.as.app ⟨Z⟩).toNatTrans.app w
              inv := (eB.inv.as.app ⟨Z⟩).toNatTrans.app w
              hom_inv_id := congrArg (fun τ => (τ.as.app ⟨Z⟩).toNatTrans.app w)
                eB.hom_inv_id
              inv_hom_id := congrArg (fun τ => (τ.as.app ⟨Z⟩).toNatTrans.app w)
                eB.inv_hom_id }
    have hcompat_app : ∀ {Z : Scheme.{u}ᵒᵖ} (w : W.obj ⟨Z⟩),
        (f.app ⟨Z⟩).toFunctor.map (eAiso w).hom =
          ((δ.app ⟨Z⟩).toFunctor.obj w).iso.hom ≫
            (f.app ⟨Z⟩).toFunctor.map (eBiso w).hom := by
      intro Z w
      have h := congrArg (fun τ => (τ.as.app ⟨Z⟩).toNatTrans.app w) hecompat
      change (f.app ⟨Z⟩).toFunctor.map (eAiso w).hom =
        𝟙 _ ≫ ((δ.app ⟨Z⟩).toFunctor.obj w).iso.hom ≫ 𝟙 _ ≫
          (f.app ⟨Z⟩).toFunctor.map (eBiso w).hom at h
      simpa only [Category.id_comp] using h
    let θab : ∀ {Z : Scheme.{u}ᵒᵖ} (g : Z.unop ⟶ T),
        (f.app ⟨Z⟩).toFunctor.obj ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩) ≅
          (f.app ⟨Z⟩).toFunctor.obj ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩) :=
      fun {Z} g => ((t.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩).iso
    -- The two objects of the pullback for `f` along `a ≫ f` attached to `g : Z ⟶ T`.
    let cA : ∀ {Z : Scheme.{u}ᵒᵖ} (g : Z.unop ⟶ T),
        CategoricalPullback (f.app ⟨Z⟩).toFunctor ((a.vcomp f).app ⟨Z⟩).toFunctor :=
      fun {Z} g => ⟨(a.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩, ⟨⟨g⟩⟩, Iso.refl _⟩
    let cB : ∀ {Z : Scheme.{u}ᵒᵖ} (g : Z.unop ⟶ T),
        CategoricalPullback (f.app ⟨Z⟩).toFunctor ((a.vcomp f).app ⟨Z⟩).toFunctor :=
      fun {Z} g => ⟨(b.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩, ⟨⟨g⟩⟩, (θab g).symm⟩
    have hvcomp_inv : ∀ {F G H : SchPseudofunctor.{u}} (η : F.StrongTrans G)
        (θ : G.StrongTrans H) {Z Z' : Scheme.{u}ᵒᵖ} (v : Z ⟶ Z') (x : F.obj ⟨Z⟩),
        ((η.vcomp θ).naturality v.toLoc).inv.toNatTrans.app x =
          (θ.naturality v.toLoc).inv.toNatTrans.app ((η.app ⟨Z⟩).toFunctor.obj x) ≫
            (θ.app ⟨Z'⟩).toFunctor.map
              ((η.naturality v.toLoc).inv.toNatTrans.app x) := by
      intro F G H η θ Z Z' v x
      change ((((𝟙 _ ≫ (θ.naturality v.toLoc).inv.toNatTrans.app
          ((η.app ⟨Z⟩).toFunctor.obj x)) ≫ 𝟙 _) ≫
          (θ.app ⟨Z'⟩).toFunctor.map
            ((η.naturality v.toLoc).inv.toNatTrans.app x)) ≫ 𝟙 _) = _
      simp only [Category.id_comp, Category.comp_id]
    have hvcomp_hom : ∀ {F G H : SchPseudofunctor.{u}} (η : F.StrongTrans G)
        (θ : G.StrongTrans H) {Z Z' : Scheme.{u}ᵒᵖ} (v : Z ⟶ Z') (x : F.obj ⟨Z⟩),
        ((η.vcomp θ).naturality v.toLoc).hom.toNatTrans.app x =
          (θ.app ⟨Z'⟩).toFunctor.map ((η.naturality v.toLoc).hom.toNatTrans.app x) ≫
            (θ.naturality v.toLoc).hom.toNatTrans.app ((η.app ⟨Z⟩).toFunctor.obj x) := by
      intro F G H η θ Z Z' v x
      change (𝟙 _ ≫ (θ.app ⟨Z'⟩).toFunctor.map
          ((η.naturality v.toLoc).hom.toNatTrans.app x) ≫
          𝟙 _ ≫ (θ.naturality v.toLoc).hom.toNatTrans.app
            ((η.app ⟨Z⟩).toFunctor.obj x) ≫ 𝟙 _) = _
      simp only [Category.id_comp, Category.comp_id]
    have hnat_hom_inv : ∀ {F G : SchPseudofunctor.{u}} (η : F.StrongTrans G)
        {Z Z' : Scheme.{u}ᵒᵖ} (v : Z ⟶ Z') (x : F.obj ⟨Z⟩),
        (η.naturality v.toLoc).hom.toNatTrans.app x ≫
          (η.naturality v.toLoc).inv.toNatTrans.app x = 𝟙 _ := by
      intro F G η Z Z' v x
      exact Cat.Hom.hom_inv_id_toNatTrans_app (η.naturality v.toLoc) x
    have hnat_inv_hom : ∀ {F G : SchPseudofunctor.{u}} (η : F.StrongTrans G)
        {Z Z' : Scheme.{u}ᵒᵖ} (v : Z ⟶ Z') (x : F.obj ⟨Z⟩),
        (η.naturality v.toLoc).inv.toNatTrans.app x ≫
          (η.naturality v.toLoc).hom.toNatTrans.app x = 𝟙 _ := by
      intro F G η Z Z' v x
      exact Cat.Hom.inv_hom_id_toNatTrans_app (η.naturality v.toLoc) x
    -- The sections of `R.toBase` attached to `a` and to `b`.
    let sA : yoneda.obj T ⟶ R.space :=
      { app := fun Z => TypeCat.ofHom fun g => R.pointOf (cA g)
        naturality := by
          intro Z Z' v
          ext g
          have h1 : R.pointOf (cA ((yoneda.obj T).map v g)) =
              R.space.map v (R.pointOf (cA g)) := by
            rw [← R.pointOf_restrict v (cA g)]
            apply R.pointOf_eq_iff.mpr
            refine ⟨CategoricalPullback.mkIso
              ((Cat.Hom.toNatIso (a.naturality v.toLoc)).app ⟨⟨g⟩⟩)
              (Iso.refl _) ?_⟩
            simp only [cA, TauCeti.Stack.twoFiberProduct.map,
              TauCeti.Stack.twoFiberProduct.mapIso_hom, Iso.refl_hom,
              CategoryTheory.Functor.map_id, Category.comp_id]
            rw [hvcomp_inv a f v ⟨⟨g⟩⟩]
            have hh : ((Cat.Hom.toNatIso (a.naturality v.toLoc)).app ⟨⟨g⟩⟩).hom =
                (a.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩ := rfl
            rw [hh]
            erw [CategoryTheory.Functor.map_id, Iso.refl_hom,
              CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
            simp only [Category.assoc]
            erw [← Category.assoc ((f.naturality v.toLoc).hom.toNatTrans.app _)
                ((f.naturality v.toLoc).inv.toNatTrans.app _)
                ((f.app ⟨Z'⟩).toFunctor.map
                  ((a.naturality v.toLoc).inv.toNatTrans.app ⟨⟨g⟩⟩)),
              hnat_hom_inv, Category.id_comp,
              ← CategoryTheory.Functor.map_comp, hnat_hom_inv,
              CategoryTheory.Functor.map_id]
          exact h1 }
    let sB : yoneda.obj T ⟶ R.space :=
      { app := fun Z => TypeCat.ofHom fun g => R.pointOf (cB g)
        naturality := by
          intro Z Z' v
          ext g
          have h1 : R.pointOf (cB ((yoneda.obj T).map v g)) =
              R.space.map v (R.pointOf (cB g)) := by
            rw [← R.pointOf_restrict v (cB g)]
            apply R.pointOf_eq_iff.mpr
            refine ⟨CategoricalPullback.mkIso
              ((Cat.Hom.toNatIso (b.naturality v.toLoc)).app ⟨⟨g⟩⟩)
              (Iso.refl _) ?_⟩
            have ht := ((t.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩).w
            have hfst : ((t.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩).fst =
                (a.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩ := by
              change _ = ((t.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).naturality
                v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩
              erw [hvcomp_hom]
              change _ = ((t.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩).fst ≫ 𝟙 _
              rw [Category.comp_id]
            have hsnd : ((t.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩).snd =
                (b.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩ := by
              change _ = ((t.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).naturality
                v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩
              erw [hvcomp_hom]
              change _ = ((t.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩).snd ≫ 𝟙 _
              rw [Category.comp_id]
            rw [hfst, hsnd] at ht
            simp only [cB, TauCeti.Stack.twoFiberProduct.map,
              TauCeti.Stack.twoFiberProduct.mapIso_hom, Iso.symm_hom, Iso.refl_hom] at ht ⊢
            rw [hvcomp_inv a f v ⟨⟨g⟩⟩]
            have ht' : (f.app ⟨Z'⟩).toFunctor.map
                  ((a.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩) ≫
                ((f.naturality v.toLoc).hom.toNatTrans.app
                    ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩) ≫
                  (X.map v.toLoc).toFunctor.map (θab g).hom ≫
                    (f.naturality v.toLoc).inv.toNatTrans.app
                      ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩)) =
                (θab ((ConcreteCategory.hom ((yoneda.obj T).map v)) g)).hom ≫
                  (f.app ⟨Z'⟩).toFunctor.map
                    ((b.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩) := ht
            have hhB : ((Cat.Hom.toNatIso (b.naturality v.toLoc)).app ⟨⟨g⟩⟩).hom =
                (b.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩ := rfl
            erw [hhB]
            erw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
            apply (Iso.cancel_iso_hom_right _ _
              (θab ((ConcreteCategory.hom ((yoneda.obj T).map v)) g))).mp
            erw [Iso.inv_hom_id]
            have ht'' : (θab ((ConcreteCategory.hom ((yoneda.obj T).map v)) g)).hom =
                (f.app ⟨Z'⟩).toFunctor.map
                    ((a.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩) ≫
                  ((f.naturality v.toLoc).hom.toNatTrans.app
                      ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩) ≫
                    (X.map v.toLoc).toFunctor.map (θab g).hom ≫
                      (f.naturality v.toLoc).inv.toNatTrans.app
                        ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩)) ≫
                    (f.app ⟨Z'⟩).toFunctor.map
                      ((b.naturality v.toLoc).inv.toNatTrans.app ⟨⟨g⟩⟩) := by
              have step1 : (θab ((ConcreteCategory.hom ((yoneda.obj T).map v)) g)).hom =
                  (θab ((ConcreteCategory.hom ((yoneda.obj T).map v)) g)).hom ≫
                    ((f.app ⟨Z'⟩).toFunctor.map
                        ((b.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩) ≫
                      (f.app ⟨Z'⟩).toFunctor.map
                        ((b.naturality v.toLoc).inv.toNatTrans.app ⟨⟨g⟩⟩)) := by
                erw [← CategoryTheory.Functor.map_comp, hnat_hom_inv,
                  CategoryTheory.Functor.map_id, Category.comp_id]
              rw [step1]
              erw [← Category.assoc, ← ht', Category.assoc]
              rfl
            rw [ht'']
            set B1 := (f.app ⟨Z'⟩).toFunctor.map
              ((b.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩) with hB1
            set B2 := (f.naturality v.toLoc).hom.toNatTrans.app
              ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩) with hB2
            set B3 := (X.map v.toLoc).toFunctor.map (θab g).inv with hB3
            set B4 := (f.naturality v.toLoc).inv.toNatTrans.app
              ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩) with hB4
            set B5 := (f.app ⟨Z'⟩).toFunctor.map
              ((a.naturality v.toLoc).inv.toNatTrans.app ⟨⟨g⟩⟩) with hB5
            set B6 := (f.app ⟨Z'⟩).toFunctor.map
              ((a.naturality v.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩) with hB6
            set B7 := (f.naturality v.toLoc).hom.toNatTrans.app
              ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩) with hB7
            set B8 := (X.map v.toLoc).toFunctor.map (θab g).hom with hB8
            set B9 := (f.naturality v.toLoc).inv.toNatTrans.app
              ((b.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩) with hB9
            set B10 := (f.app ⟨Z'⟩).toFunctor.map
              ((b.naturality v.toLoc).inv.toNatTrans.app ⟨⟨g⟩⟩) with hB10
            have hc1 : B5 ≫ B6 = 𝟙 _ := by
              rw [hB5, hB6]
              erw [← CategoryTheory.Functor.map_comp, hnat_inv_hom a v ⟨⟨g⟩⟩,
                CategoryTheory.Functor.map_id]
            have hc2 : B4 ≫ B7 = 𝟙 _ := by
              rw [hB4, hB7]
              exact hnat_inv_hom f v _
            have hc3 : B3 ≫ B8 = 𝟙 _ := by
              rw [hB3, hB8]
              erw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
                CategoryTheory.Functor.map_id]
            have hc4 : B2 ≫ B9 = 𝟙 _ := by
              rw [hB2, hB9]
              exact hnat_hom_inv f v _
            have hc5 : B1 ≫ B10 = 𝟙 _ := by
              rw [hB1, hB10]
              erw [← CategoryTheory.Functor.map_comp, hnat_hom_inv b v ⟨⟨g⟩⟩,
                CategoryTheory.Functor.map_id]
            calc (B1 ≫ B2 ≫ B3 ≫ B4 ≫ B5) ≫ (B6 ≫ ((B7 ≫ B8 ≫ B9) ≫ B10))
                = B1 ≫ ((B2 ≫ B3 ≫ B4 ≫ B5) ≫ (B6 ≫ ((B7 ≫ B8 ≫ B9) ≫ B10))) :=
                  Category.assoc _ _ _
              _ = B1 ≫ B2 ≫ ((B3 ≫ B4 ≫ B5) ≫ (B6 ≫ ((B7 ≫ B8 ≫ B9) ≫ B10))) :=
                  congrArg _ (Category.assoc _ _ _)
              _ = B1 ≫ B2 ≫ B3 ≫ ((B4 ≫ B5) ≫ (B6 ≫ ((B7 ≫ B8 ≫ B9) ≫ B10))) :=
                  congrArg _ (congrArg _ (Category.assoc _ _ _))
              _ = B1 ≫ B2 ≫ B3 ≫ B4 ≫ (B5 ≫ (B6 ≫ ((B7 ≫ B8 ≫ B9) ≫ B10))) :=
                  congrArg _ (congrArg _ (congrArg _ (Category.assoc _ _ _)))
              _ = B1 ≫ B2 ≫ B3 ≫ B4 ≫ ((B5 ≫ B6) ≫ ((B7 ≫ B8 ≫ B9) ≫ B10)) :=
                  congrArg _ (congrArg _ (congrArg _ (congrArg _
                    (Category.assoc B5 B6 _).symm)))
              _ = B1 ≫ B2 ≫ B3 ≫ B4 ≫ (B5 ≫ B6) ≫ B7 ≫ ((B8 ≫ B9) ≫ B10) :=
                  congrArg _ (congrArg _ (congrArg _ (congrArg _
                    (congrArg _ (Category.assoc _ _ _)))))
              _ = B1 ≫ B2 ≫ B3 ≫ B4 ≫ (B5 ≫ B6) ≫ B7 ≫ B8 ≫ B9 ≫ B10 :=
                  congrArg _ (congrArg _ (congrArg _ (congrArg _
                    (congrArg _ (congrArg _ (Category.assoc _ _ _))))))
              _ = B1 ≫ B2 ≫ B3 ≫ B4 ≫ B7 ≫ B8 ≫ B9 ≫ B10 := by
                  erw [hc1, Category.id_comp]
              _ = B1 ≫ B2 ≫ B3 ≫ B8 ≫ B9 ≫ B10 := by
                  erw [← Category.assoc B4 B7, hc2, Category.id_comp]
              _ = B1 ≫ B2 ≫ B9 ≫ B10 := by
                  erw [← Category.assoc B3 B8, hc3, Category.id_comp]
              _ = B1 ≫ B10 := by
                  erw [← Category.assoc B2 B9, hc4, Category.id_comp]
              _ = 𝟙 _ := hc5
          exact h1 }
    have hsA : sA ≫ R.toBase = 𝟙 (yoneda.obj T) := by
      ext Z g
      change R.toBase.app Z (R.pointOf (cA g)) = g
      rw [R.toBase_app]
      obtain ⟨e⟩ := (R.pointOf_eq_iff).mp (R.pointOf_objOf (R.pointOf (cA g))).symm
      exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e.hom.snd).symm
    have hsB : sB ≫ R.toBase = 𝟙 (yoneda.obj T) := by
      ext Z g
      change R.toBase.app Z (R.pointOf (cB g)) = g
      rw [R.toBase_app]
      obtain ⟨e⟩ := (R.pointOf_eq_iff).mp (R.pointOf_objOf (R.pointOf (cB g))).symm
      exact (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e.hom.snd).symm
    have hexists : ∀ {Z : Scheme.{u}ᵒᵖ} (g : Z.unop ⟶ T),
        sB.app Z g = sA.app Z g →
        ∃ μ : (a.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅ (b.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩,
          (f.app ⟨Z⟩).toFunctor.map μ.hom = (θab g).hom := by
      intro Z g hg
      have hg' : R.pointOf (cB g) = R.pointOf (cA g) := hg
      obtain ⟨e⟩ := (R.pointOf_eq_iff).mp hg'
      refine ⟨((CategoricalPullback.π₁ _ _).mapIso e).symm, ?_⟩
      have hw := e.hom.w
      have hsnd : e.hom.snd = 𝟙 _ := by
        let x1 : ULift.{u + 1} (Discrete ((yoneda.obj T).obj Z)) := (cB g).snd
        let x2 : ULift.{u + 1} (Discrete ((yoneda.obj T).obj Z)) := (cA g).snd
        exact Subsingleton.elim (α := x1.down ⟶ x2.down) e.hom.snd (𝟙 _)
      rw [hsnd] at hw
      simp only [cA, cB, Iso.refl_hom, Iso.symm_hom] at hw
      erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id] at hw
      have hφ : (f.app ⟨Z⟩).toFunctor.mapIso
          ((CategoricalPullback.π₁ _ _).mapIso e) = (θab g).symm := Iso.ext hw
      have h2 := congrArg Iso.inv hφ
      exact h2
    have hunique : ∀ {Z : Scheme.{u}ᵒᵖ} (g : Z.unop ⟶ T)
        (μ₁ μ₂ : (a.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅ (b.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩),
        (f.app ⟨Z⟩).toFunctor.map μ₁.hom = (θab g).hom →
        (f.app ⟨Z⟩).toFunctor.map μ₂.hom = (θab g).hom → μ₁.hom = μ₂.hom := by
      intro Z g μ₁ μ₂ h1 h2
      let γ₁ : cB g ≅ cA g := CategoricalPullback.mkIso μ₁.symm (Iso.refl _) (by
        have h3 : (f.app ⟨Z⟩).toFunctor.map μ₁.inv = (θab g).inv := by
          have hφ : (f.app ⟨Z⟩).toFunctor.mapIso μ₁ = θab g := Iso.ext h1
          have h4 := congrArg Iso.inv hφ
          simpa using h4
        change (f.app ⟨Z⟩).toFunctor.map μ₁.inv ≫ (𝟙 _) =
          (θab g).inv ≫ ((a.vcomp f).app ⟨Z⟩).toFunctor.map (𝟙 _)
        erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
        exact h3)
      let γ₂ : cB g ≅ cA g := CategoricalPullback.mkIso μ₂.symm (Iso.refl _) (by
        have h3 : (f.app ⟨Z⟩).toFunctor.map μ₂.inv = (θab g).inv := by
          have hφ : (f.app ⟨Z⟩).toFunctor.mapIso μ₂ = θab g := Iso.ext h2
          have h4 := congrArg Iso.inv hφ
          simpa using h4
        change (f.app ⟨Z⟩).toFunctor.map μ₂.inv ≫ (𝟙 _) =
          (θab g).inv ≫ ((a.vcomp f).app ⟨Z⟩).toFunctor.map (𝟙 _)
        erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
        exact h3)
      have hhom : γ₁.hom = γ₂.hom := (R.subsingleton_hom Z _ _).elim _ _
      have hf : μ₁.symm.hom = μ₂.symm.hom := congrArg CategoricalPullback.Hom.fst hhom
      have h4 : μ₁.symm = μ₂.symm := Iso.ext hf
      simpa using congrArg Iso.inv h4
    have hEqAlg : IsAlgebraicSpace (pullback sB sA) :=
      isAlgebraicSpace_pullback sB sA (IsAlgebraicSpace.yoneda_obj T)
        (IsAlgebraicSpace.yoneda_obj T) R.isAlgebraicSpace
    have hEqFstSnd : ∀ {Z : Scheme.{u}ᵒᵖ} (p : (pullback sB sA).obj Z),
        (pullback.fst sB sA).app Z p = (pullback.snd sB sA).app Z p := by
      intro Z p
      have hcond : sB.app Z ((pullback.fst sB sA).app Z p) =
          sA.app Z ((pullback.snd sB sA).app Z p) := by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := sB) (g := sA)) Z) p
        exact h
      have h := congrArg (R.toBase.app Z) hcond
      change ((sB ≫ R.toBase).app Z ((pullback.fst sB sA).app Z p)) =
        ((sA ≫ R.toBase).app Z ((pullback.snd sB sA).app Z p)) at h
      rw [hsB, hsA] at h
      exact h
    have hEqExt : ∀ {Z : Scheme.{u}ᵒᵖ} {p q : (pullback sB sA).obj Z},
        (pullback.snd sB sA).app Z p = (pullback.snd sB sA).app Z q →
        (pullback.fst sB sA).app Z p = (pullback.fst sB sA).app Z q → p = q := by
      intro Z p q hp1 hp2
      apply yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · apply yonedaEquiv.injective
        simpa [yonedaEquiv] using hp2
      · apply yonedaEquiv.injective
        simpa [yonedaEquiv] using hp1
    have hEqOf : ∀ {Z : Scheme.{u}ᵒᵖ} (p : (pullback sB sA).obj Z),
        sB.app Z ((pullback.snd sB sA).app Z p) =
          sA.app Z ((pullback.snd sB sA).app Z p) := by
      intro Z p
      have hcond : sB.app Z ((pullback.fst sB sA).app Z p) =
          sA.app Z ((pullback.snd sB sA).app Z p) := by
        have h := ConcreteCategory.congr_hom
          (NatTrans.congr_app (pullback.condition (f := sB) (g := sA)) Z) p
        exact h
      rw [hEqFstSnd p] at hcond
      exact hcond
    have hEqPoint : ∀ {Z : Scheme.{u}ᵒᵖ} (g : Z.unop ⟶ T),
        sB.app Z g = sA.app Z g →
        ∃ p : (pullback sB sA).obj Z, (pullback.snd sB sA).app Z p = g := by
      intro Z g hg
      let zh : yoneda.obj Z.unop ⟶ pullback sB sA :=
        pullback.lift (yoneda.map g) (yoneda.map g) (by
          apply yonedaEquiv.injective
          change sB.app Z (𝟙 Z.unop ≫ g) = sA.app Z (𝟙 Z.unop ≫ g)
          simp only [Category.id_comp]
          exact hg)
      refine ⟨zh.app Z (𝟙 Z.unop), ?_⟩
      change (zh ≫ pullback.snd sB sA).app Z (𝟙 Z.unop) = g
      simp only [zh, pullback.lift_snd]
      change (𝟙 Z.unop ≫ g) = g
      rw [Category.id_comp]
    have thinδ : ∀ {Z : Scheme.{u}ᵒᵖ}
        {z₁ z₂ : CategoricalPullback (δ.app ⟨Z⟩).toFunctor (t.app ⟨Z⟩).toFunctor}
        (k l : z₁ ⟶ z₂), k = l := by
      intro Z z₁ z₂ k l
      have hsnd : k.snd = l.snd := by
        let x1 : ULift.{u + 1} (Discrete ((yoneda.obj T).obj Z)) := z₁.snd
        let x2 : ULift.{u + 1} (Discrete ((yoneda.obj T).obj Z)) := z₂.snd
        exact Subsingleton.elim (α := x1.down ⟶ x2.down) k.snd l.snd
      have hδ : (δ.app ⟨Z⟩).toFunctor.map k.fst =
          (δ.app ⟨Z⟩).toFunctor.map l.fst := by
        have hk := k.w
        have hl := l.w
        rw [hsnd] at hk
        exact (Iso.cancel_iso_hom_right _ _ z₂.iso).mp (hk.trans hl.symm)
      have hδfst : ((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z⟩).toFunctor.map
            k.fst =
          ((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z⟩).toFunctor.map
            l.fst :=
        congrArg CategoricalPullback.Hom.fst hδ
      have hnat_k : ((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z⟩).toFunctor.map
            k.fst ≫ (eAiso z₂.fst).hom = (eAiso z₁.fst).hom ≫ k.fst :=
        (eA.hom.as.app ⟨Z⟩).toNatTrans.naturality k.fst
      have hnat_l : ((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z⟩).toFunctor.map
            l.fst ≫ (eAiso z₂.fst).hom = (eAiso z₁.fst).hom ≫ l.fst :=
        (eA.hom.as.app ⟨Z⟩).toNatTrans.naturality l.fst
      have hfst : k.fst = l.fst := ((eAiso z₁.fst).cancel_iso_hom_left k.fst l.fst).mp <|
        hnat_k.symm.trans ((congrArg (· ≫ (eAiso z₂.fst).hom) hδfst).trans hnat_l)
      exact CategoricalPullback.hom_ext hfst hsnd
    let μof : ∀ {Z : Scheme.{u}ᵒᵖ} (p : (pullback sB sA).obj Z),
        (a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z p⟩⟩ ≅
          (b.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z p⟩⟩ :=
      fun {Z} p => Classical.choose (hexists _ (hEqOf p))
    have hμof : ∀ {Z : Scheme.{u}ᵒᵖ} (p : (pullback sB sA).obj Z),
        (f.app ⟨Z⟩).toFunctor.map (μof p).hom =
          (θab ((pullback.snd sB sA).app Z p)).hom :=
      fun {Z} p => Classical.choose_spec (hexists _ (hEqOf p))
    let equivObj : ∀ {Z : Scheme.{u}ᵒᵖ} (p : (pullback sB sA).obj Z),
        CategoricalPullback (δ.app ⟨Z⟩).toFunctor (t.app ⟨Z⟩).toFunctor :=
      fun {Z} p => ⟨(a.app ⟨Z⟩).toFunctor.obj ⟨⟨(pullback.snd sB sA).app Z p⟩⟩,
        ⟨⟨(pullback.snd sB sA).app Z p⟩⟩,
        CategoricalPullback.mkIso (eAiso _) (eBiso _ ≪≫ μof p) (by
          change (f.app ⟨Z⟩).toFunctor.map (eAiso _).hom ≫
              (θab ((pullback.snd sB sA).app Z p)).hom =
            ((δ.app ⟨Z⟩).toFunctor.obj _).iso.hom ≫
              (f.app ⟨Z⟩).toFunctor.map ((eBiso _) ≪≫ μof p).hom
          simp only [Iso.trans_hom, CategoryTheory.Functor.map_comp]
          rw [← Category.assoc, ← hcompat_app, hμof p])⟩
    let equivF : ∀ Z : Scheme.{u}ᵒᵖ,
        (Pseudofunctor.ofPresheaf.{u + 1} (pullback sB sA)).obj ⟨Z⟩ ⥤
          CategoricalPullback (δ.app ⟨Z⟩).toFunctor (t.app ⟨Z⟩).toFunctor :=
      fun Z => { obj := fun p => equivObj p.down.as
                 map := fun {p p'} k => by
                   have hpp : p = p' := by
                     apply ULift.ext
                     apply Discrete.ext
                     exact Discrete.eq_of_hom k
                   subst hpp
                   exact 𝟙 _
                 map_id := fun p => thinδ _ _
                 map_comp := fun f g => thinδ _ _ }
    have hequivF : ∀ Z : Scheme.{u}ᵒᵖ, (equivF Z).IsEquivalence := by
      intro Z
      haveI : (equivF Z).Faithful := ⟨fun {p p'} k l _ => by
        let x1 : ULift.{u + 1} (Discrete ((pullback sB sA).obj Z)) := p
        let x2 : ULift.{u + 1} (Discrete ((pullback sB sA).obj Z)) := p'
        exact Subsingleton.elim (α := x1.down ⟶ x2.down) k l⟩
      haveI : (equivF Z).Full := ⟨fun {p p'} k => by
        have hg : (pullback.snd sB sA).app Z p.down.as =
            (pullback.snd sB sA).app Z p'.down.as :=
          Discrete.eq_of_hom k.snd
        have hfst : (pullback.fst sB sA).app Z p.down.as =
            (pullback.fst sB sA).app Z p'.down.as := by
          rw [hEqFstSnd p.down.as, hEqFstSnd p'.down.as]
          exact hg
        have hpp : p.down.as = p'.down.as := hEqExt hg hfst
        have hpp' : p = p' := ULift.ext (Discrete.ext hpp)
        subst hpp'
        exact ⟨𝟙 _, thinδ _ _⟩⟩
      have hnatA : ∀ {x y : W.obj ⟨Z⟩} (u : x ⟶ y),
          ((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z⟩).toFunctor.map u ≫
            (eAiso y).hom = (eAiso x).hom ≫ u :=
        fun u => (eA.hom.as.app ⟨Z⟩).toNatTrans.naturality u
      have hnatB : ∀ {x y : W.obj ⟨Z⟩} (u : x ⟶ y),
          ((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).app ⟨Z⟩).toFunctor.map u ≫
            (eBiso y).hom = (eBiso x).hom ≫ u :=
        fun u => (eB.hom.as.app ⟨Z⟩).toNatTrans.naturality u
      haveI : (equivF Z).EssSurj := ⟨fun z => by
        obtain ⟨w, gobj, τ⟩ := z
        let g : Z.unop ⟶ T := pt (yoneda.obj T) gobj
        let β1 : w ≅ (a.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩ :=
          (eAiso w).symm ≪≫ (CategoricalPullback.π₁ _ _).mapIso τ
        let β2 : w ≅ (b.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩ :=
          (eBiso w).symm ≪≫ (CategoricalPullback.π₂ _ _).mapIso τ
        have hτfst : τ.hom.fst = (eAiso w).hom ≫ β1.hom := by
          change τ.hom.fst = (eAiso w).hom ≫ ((eAiso w).inv ≫ τ.hom.fst)
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        have hτsnd : τ.hom.snd = (eBiso w).hom ≫ β2.hom := by
          change τ.hom.snd = (eBiso w).hom ≫ ((eBiso w).inv ≫ τ.hom.snd)
          rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        have hμ : (f.app ⟨Z⟩).toFunctor.map (β1.symm ≪≫ β2).hom = (θab g).hom := by
          have hw3 : ((δ.app ⟨Z⟩).toFunctor.obj w).iso.hom ≫
                ((f.app ⟨Z⟩).toFunctor.map (eBiso w).hom ≫
                  ((f.app ⟨Z⟩).toFunctor.map β1.hom ≫ (θab g).hom)) =
              ((δ.app ⟨Z⟩).toFunctor.obj w).iso.hom ≫
                ((f.app ⟨Z⟩).toFunctor.map (eBiso w).hom ≫
                  (f.app ⟨Z⟩).toFunctor.map β2.hom) := by
            rw [← Category.assoc, ← hcompat_app, ← Category.assoc,
              ← CategoryTheory.Functor.map_comp, ← hτfst]
            exact τ.hom.w.trans (by rw [hτsnd]; erw [CategoryTheory.Functor.map_comp]; rfl)
          have hw4 : (f.app ⟨Z⟩).toFunctor.map (eBiso w).hom ≫
                ((f.app ⟨Z⟩).toFunctor.map β1.hom ≫ (θab g).hom) =
              (f.app ⟨Z⟩).toFunctor.map (eBiso w).hom ≫
                (f.app ⟨Z⟩).toFunctor.map β2.hom :=
            (Iso.cancel_iso_hom_left _ _ _).mp hw3
          have hw5 : (f.app ⟨Z⟩).toFunctor.map β1.hom ≫ (θab g).hom =
              (f.app ⟨Z⟩).toFunctor.map β2.hom :=
            (Iso.cancel_iso_hom_left ((f.app ⟨Z⟩).toFunctor.mapIso (eBiso w)) _ _).mp hw4
          calc (f.app ⟨Z⟩).toFunctor.map (β1.symm ≪≫ β2).hom
              = (f.app ⟨Z⟩).toFunctor.map β1.inv ≫
                  (f.app ⟨Z⟩).toFunctor.map β2.hom := by
                simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_comp]
            _ = (f.app ⟨Z⟩).toFunctor.map β1.inv ≫
                  ((f.app ⟨Z⟩).toFunctor.map β1.hom ≫ (θab g).hom) := by rw [hw5]
            _ = ((f.app ⟨Z⟩).toFunctor.map β1.inv ≫
                  (f.app ⟨Z⟩).toFunctor.map β1.hom) ≫ (θab g).hom := by
                rw [← Category.assoc]
            _ = (θab g).hom := by
                rw [← CategoryTheory.Functor.map_comp, β1.inv_hom_id,
                  CategoryTheory.Functor.map_id, Category.id_comp]
        obtain ⟨p, hp_snd⟩ := hEqPoint g (by
          apply (R.pointOf_eq_iff (c := cB g) (d := cA g)).mpr
          refine ⟨CategoricalPullback.mkIso (β1.symm ≪≫ β2).symm (Iso.refl _) ?_⟩
          have h3 : (f.app ⟨Z⟩).toFunctor.map (β1.symm ≪≫ β2).inv = (θab g).inv := by
            have hφ : (f.app ⟨Z⟩).toFunctor.mapIso (β1.symm ≪≫ β2) = θab g :=
              Iso.ext hμ
            have h4 := congrArg Iso.inv hφ
            simpa using h4
          change (f.app ⟨Z⟩).toFunctor.map (β1.symm ≪≫ β2).inv ≫ (𝟙 _) =
            (θab g).inv ≫ ((a.vcomp f).app ⟨Z⟩).toFunctor.map (𝟙 _)
          erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
          exact h3)
        have hsndproof : (⟨⟨(pullback.snd sB sA).app Z p⟩⟩ :
            ULift.{u + 1} (Discrete ((yoneda.obj T).obj Z))) = gobj := by
          apply ULift.ext
          apply Discrete.ext
          exact hp_snd
        subst hsndproof
        refine ⟨⟨⟨p⟩⟩, ⟨?_⟩⟩
        let fstiso : (equivObj p).fst ≅ w := β1.symm
        let sndiso : (equivObj p).snd ≅ ⟨⟨(pullback.snd sB sA).app Z p⟩⟩ := Iso.refl _
        refine CategoricalPullback.mkIso fstiso sndiso ?_
        apply CategoricalPullback.hom_ext
        · change ((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z⟩).toFunctor.map
              fstiso.hom ≫ τ.hom.fst =
            (eAiso ((a.app ⟨Z⟩).toFunctor.obj
              ⟨⟨(pullback.snd sB sA).app Z p⟩⟩)).hom ≫
              (a.app ⟨Z⟩).toFunctor.map sndiso.hom
          erw [show fstiso.hom = β1.inv from rfl, hτfst, ← Category.assoc,
            hnatA β1.inv, Category.assoc, β1.inv_hom_id, Category.comp_id,
            show sndiso.hom = 𝟙 _ from rfl, CategoryTheory.Functor.map_id,
            Category.comp_id]
          rfl
        · change ((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).app ⟨Z⟩).toFunctor.map
              fstiso.hom ≫ τ.hom.snd =
            ((eBiso ((a.app ⟨Z⟩).toFunctor.obj
                ⟨⟨(pullback.snd sB sA).app Z p⟩⟩)).hom ≫ (μof p).hom) ≫
              (b.app ⟨Z⟩).toFunctor.map sndiso.hom
          have hunique_eq : (μof p).hom = (β1.symm ≪≫ β2).hom :=
            hunique _ _ _ (hμof p) hμ
          have hunique_eq : (μof p).hom = (β1.symm ≪≫ β2).hom :=
            hunique _ _ _ (hμof p) hμ
          erw [show fstiso.hom = β1.inv from rfl, hτsnd, ← Category.assoc,
            hnatB β1.inv, Category.assoc]
          change (eBiso ((a.app ⟨Z⟩).toFunctor.obj ⟨⟨g⟩⟩)).hom ≫
              (β1.symm ≪≫ β2).hom =
            ((eBiso ((a.app ⟨Z⟩).toFunctor.obj
                ⟨⟨(pullback.snd sB sA).app Z p⟩⟩)).hom ≫ (μof p).hom) ≫
              (b.app ⟨Z⟩).toFunctor.map sndiso.hom
          erw [← hunique_eq, show sndiso.hom = 𝟙 _ from rfl,
            CategoryTheory.Functor.map_id, Category.comp_id]
          rfl⟩
      exact {}
    have hnatA' : ∀ {Z Z' : Scheme.{u}ᵒᵖ} (u : Z ⟶ Z') (x : W.obj ⟨Z⟩),
        (eAiso ((W.map u.toLoc).toFunctor.obj x)).hom =
          ((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).naturality
              u.toLoc).hom.toNatTrans.app x ≫
            (W.map u.toLoc).toFunctor.map ((eAiso x).hom) := by
      intro Z Z' u x
      have h := congrArg (fun τ => τ.toNatTrans.app x)
        (eA.hom.as.naturality u.toLoc)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_toNatTrans,
        Cat.whiskerRight_toNatTrans,
        CategoryTheory.Functor.whiskerLeft_app, CategoryTheory.Functor.whiskerRight_app,
        hvcomp_hom (Classical.choose ((twoFibreProduct_universal.{u, u + 1} f f W).1 (𝟙 W) (𝟙 W)
          (Iso.refl _))) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f) u x] at h
      change (eA.hom.as.app ⟨Z'⟩).toNatTrans.app ((W.map u.toLoc).toFunctor.obj x) ≫
          ((𝟙 W : W.StrongTrans W).naturality u.toLoc).hom.toNatTrans.app x =
        (((Classical.choose ((twoFibreProduct_universal.{u, u + 1} f f W).1 (𝟙 W) (𝟙 W)
            (Iso.refl _))).vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f)).naturality u.toLoc).hom.toNatTrans.app x ≫
          (W.map u.toLoc).toFunctor.map ((eA.hom.as.app ⟨Z⟩).toNatTrans.app x) at h
      rw [hvcomp_hom] at h
      rw [Pseudofunctor.StrongTrans.id_naturality_hom_app] at h
      erw [Category.comp_id] at h
      show (eAiso ((W.map u.toLoc).toFunctor.obj x)).hom =
        (((Classical.choose ((twoFibreProduct_universal.{u, u + 1} f f W).1 (𝟙 W) (𝟙 W)
            (Iso.refl _))).vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f f)).naturality u.toLoc).hom.toNatTrans.app x ≫
          (W.map u.toLoc).toFunctor.map ((eAiso x).hom)
      rw [hvcomp_hom]
      simp only [eAiso]
      exact h
    have hnatB' : ∀ {Z Z' : Scheme.{u}ᵒᵖ} (u : Z ⟶ Z') (x : W.obj ⟨Z⟩),
        (eBiso ((W.map u.toLoc).toFunctor.obj x)).hom =
          ((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).naturality
              u.toLoc).hom.toNatTrans.app x ≫
            (W.map u.toLoc).toFunctor.map ((eBiso x).hom) := by
      intro Z Z' u x
      have h := congrArg (fun τ => τ.toNatTrans.app x)
        (eB.hom.as.naturality u.toLoc)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_toNatTrans,
        Cat.whiskerRight_toNatTrans,
        CategoryTheory.Functor.whiskerLeft_app, CategoryTheory.Functor.whiskerRight_app,
        hvcomp_hom (Classical.choose ((twoFibreProduct_universal.{u, u + 1} f f W).1 (𝟙 W) (𝟙 W)
          (Iso.refl _))) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f) u x] at h
      change (eB.hom.as.app ⟨Z'⟩).toNatTrans.app ((W.map u.toLoc).toFunctor.obj x) ≫
          ((𝟙 W : W.StrongTrans W).naturality u.toLoc).hom.toNatTrans.app x =
        (((Classical.choose ((twoFibreProduct_universal.{u, u + 1} f f W).1 (𝟙 W) (𝟙 W)
            (Iso.refl _))).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f)).naturality u.toLoc).hom.toNatTrans.app x ≫
          (W.map u.toLoc).toFunctor.map ((eB.hom.as.app ⟨Z⟩).toNatTrans.app x) at h
      rw [hvcomp_hom] at h
      rw [Pseudofunctor.StrongTrans.id_naturality_hom_app] at h
      erw [Category.comp_id] at h
      show (eBiso ((W.map u.toLoc).toFunctor.obj x)).hom =
        (((Classical.choose ((twoFibreProduct_universal.{u, u + 1} f f W).1 (𝟙 W) (𝟙 W)
            (Iso.refl _))).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f f)).naturality u.toLoc).hom.toNatTrans.app x ≫
          (W.map u.toLoc).toFunctor.map ((eBiso x).hom)
      rw [hvcomp_hom]
      simp only [eBiso]
      exact h
    have hnatA_gen : ∀ {Z' : Scheme.{u}ᵒᵖ} {x y : W.obj ⟨Z'⟩} (v : x ⟶ y),
        ((δ.vcomp (TauCeti.Stack.twoFiberProduct.fst f f)).app ⟨Z'⟩).toFunctor.map v ≫
          (eAiso y).hom = (eAiso x).hom ≫ v := by
      intro Z' x y v
      exact (eA.hom.as.app ⟨Z'⟩).toNatTrans.naturality v
    have hnatB_gen : ∀ {Z' : Scheme.{u}ᵒᵖ} {x y : W.obj ⟨Z'⟩} (v : x ⟶ y),
        ((δ.vcomp (TauCeti.Stack.twoFiberProduct.snd f f)).app ⟨Z'⟩).toFunctor.map v ≫
          (eBiso y).hom = (eBiso x).hom ≫ v := by
      intro Z' x y v
      exact (eB.hom.as.app ⟨Z'⟩).toNatTrans.naturality v
    have hnatF : ∀ {Z Z' : Scheme.{u}ᵒᵖ} (u : Z ⟶ Z'),
        ((Pseudofunctor.ofPresheaf.{u + 1} (pullback sB sA)).map u.toLoc).toFunctor ⋙ equivF Z' ≅
          equivF Z ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} δ t u :=
      hnatF_aux (δ := δ) (t := t) (Sph := R.space) (sA := sA)
        (sB := sB) (θab := θab) (μof := μof) (eAiso := eAiso) (eBiso := eBiso) (fun g => rfl) hμof
        hcompat_app hunique thinδ hnatA' hnatB' hnatA_gen hnatB_gen
    have hholds : HoldsViaSome @Etale (pullback.snd sB sA) :=
      holdsViaSome_etale_of_section_pullback R.isAlgebraicSpace (𝟙 (yoneda.obj T))
        R.toBase sB sA (pullback.snd sB sA) (Iso.refl _) hsB hsA (by simp)
        ⟨⟨T, 𝟙 (yoneda.obj T), EtaleAtlas.of_isIso _⟩, by simp; infer_instance⟩ hR
    let Rδ : SpaceRep δ t :=
      { space := pullback sB sA
        isAlgebraicSpace := hEqAlg
        equiv := equivF
        isEquivalence := hequivF
        naturality := hnatF }
    refine ⟨Rδ, ?_⟩
    have htoBase : Rδ.toBase = pullback.snd sB sA := by
      ext Z p
      change Rδ.toBase.app Z p = (pullback.snd sB sA).app Z p
      rw [SpaceRep.toBase_app]
      rfl
    rw [htoBase]
    exact hholds

end HodgeAtoms.Stack
