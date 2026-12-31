module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_identity
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_composition
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_product_projection
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_projection
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapComp_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId_app
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  (α : P ⟶ Q)

set_option quotPrecheck false

set_option hygiene false in
local notation "D(" P ")" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option backward.isDefEq.respectTransparency false in
def scalarDomainMorphismApp (T : LocallyDiscrete Cᵒᵖ) :
    (D(P)).obj T ⥤ (D(Q)).obj T :=
  let f := ((scalarProdSnd R X).app T).toFunctor
  let p := ((totalStackProj P).app T).toFunctor
  let q := ((totalStackProj Q).app T).toFunctor
  (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback f q ((D(P)).obj T)).obj
    { fst := CategoricalPullback.π₁ f p
      snd := CategoricalPullback.π₂ f p ⋙ Pseudofunctor.CoGrothendieck.map ((ι X T.as.unop).op.toPseudofunctor.whiskerLeft α)
      iso := NatIso.ofComponents (fun a => a.iso) (fun k => k.w) }

local notation "Uₚ" => D(P)
local notation "Uᵩ" => D(Q)
local notation "A" => fun T => (scalarDomainMorphismApp α T).toCatHom
local notation "source(" f ", " a ")" =>
  (((Uₚ).map (f)).toFunctor ⋙ scalarDomainMorphismApp α _).obj (a)
local notation "target(" f ", " a ")" =>
  (scalarDomainMorphismApp α _ ⋙ ((Uᵩ).map (f)).toFunctor).obj (a)

set_option backward.isDefEq.respectTransparency false in
def scalarDomainRestrictionSquare : Prop :=
  ∀ {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U) (a : (Uₚ).obj T),
    ((scalarProdSnd R X).app U).toFunctor.map (𝟙 (source(f, a)).fst) ≫
        (target(f, a)).iso.hom =
      (source(f, a)).iso.hom ≫ ((totalStackProj Q).app U).toFunctor.map
        (totalStackMorphismRestrictionApp α f.as.unop a.snd).hom

set_option backward.isDefEq.respectTransparency false in
def scalarDomainRestrictionApp (h : scalarDomainRestrictionSquare (R := R) α)
    {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U) (a : (Uₚ).obj T) :
    source(f, a) ≅ target(f, a) :=
  CategoricalPullback.mkIso (Iso.refl _) (totalStackMorphismRestrictionApp α f.as.unop a.snd)
    (h f a)

set_option backward.isDefEq.respectTransparency false in
/-- The canonical restriction comparisons are natural on arrows of the source
scalar action domain. The left composite uses the source composite functor
`((Uₚ).map f) ⋙ scalarDomainMorphismApp α U`; the right uses the target
composite functor `scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f)`. -/
def scalarDomainRestrictionNaturality (h : scalarDomainRestrictionSquare (R := R) α) : Prop :=
  ∀ {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U) {a b : (Uₚ).obj T} (k : a ⟶ b),
    (((Uₚ).map f).toFunctor ⋙ scalarDomainMorphismApp α U).map k ≫
        (scalarDomainRestrictionApp α h f b).hom =
      (scalarDomainRestrictionApp α h f a).hom ≫
        (scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f).toFunctor).map k

set_option backward.isDefEq.respectTransparency false in
/-- For each test morphism, the restriction coherence is the natural
isomorphism whose component at a source scalar-domain object is the canonical
pullback isomorphism `scalarDomainRestrictionApp`: identity on the scalar
factor and the total-stack restriction comparison on the other factor. -/
def scalarDomainRestriction (h : scalarDomainRestrictionSquare (R := R) α)
    (hn : scalarDomainRestrictionNaturality (R := R) α h) {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U) :
    (Uₚ).map f ≫ A U ≅ A T ≫ (Uᵩ).map f :=
  Cat.Hom.isoMk (NatIso.ofComponents (scalarDomainRestrictionApp α h f) (hn f))

@[blueprint "_private.HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.scalar_domain_morphism_laws.0.HodgeAtoms.Stack.scalarDomainMorphismProjection"]
private theorem scalarDomainMorphismProjection :
    totalStackMorphism α ≫ totalStackProj Q = totalStackProj P := by
  have happ : (totalStackMorphism α ≫ totalStackProj Q).app = (totalStackProj P).app := by
    funext T
    rfl
  have hnat : ∀ {a b : LocallyDiscrete Cᵒᵖ} (f : a ⟶ b),
      (totalStackMorphism α ≫ totalStackProj Q).naturality (a := a) (b := b) f =
        (totalStackProj P).naturality (a := a) (b := b) f := by
    intro a b f
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
    simp only [totalStackProj, totalStackMorphism, Functor.toCatHom_toFunctor,
      Cat.Hom.isoMk_hom, NatTrans.toCatHom₂_toNatTrans]
    change (Pseudofunctor.CoGrothendieck.forget ((ι X (unop b.as)).op.toPseudofunctor.comp Q)).map
        ((totalStackMorphismRestrictionApp α f.as.unop x).hom) ≫ 𝟙 _ = 𝟙 _
    exact CategoryTheory.Category.comp_id _
  have e₁ : totalStackMorphism α ≫ totalStackProj Q =
      ({ app := (totalStackMorphism α ≫ totalStackProj Q).app,
         naturality := (totalStackMorphism α ≫ totalStackProj Q).naturality,
         naturality_naturality := (totalStackMorphism α ≫ totalStackProj Q).naturality_naturality,
         naturality_id := (totalStackMorphism α ≫ totalStackProj Q).naturality_id,
         naturality_comp := (totalStackMorphism α ≫ totalStackProj Q).naturality_comp } :
        Pseudofunctor.StrongTrans (totalStack P) X) := rfl
  have e₂ : totalStackProj P =
      ({ app := (totalStackProj P).app,
         naturality := (totalStackProj P).naturality,
         naturality_naturality := (totalStackProj P).naturality_naturality,
         naturality_id := (totalStackProj P).naturality_id,
         naturality_comp := (totalStackProj P).naturality_comp } :
        Pseudofunctor.StrongTrans (totalStack P) X) := rfl
  simp only [e₁, e₂]
  congr 1
  · funext a b f
    exact hnat f

set_option backward.isDefEq.respectTransparency false in
private theorem scalarProdSnd_naturality_hom_app {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U)
    (y : (scalarProdPseudofunctor R X).obj T) :
    ((scalarProdSnd R X).naturality f.as.toLoc).hom.toNatTrans.app y = 𝟙 _ := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem totalStackProj_naturality_inv_app
    {Qp : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
    {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U) (y : (totalStack Qp).obj T) :
    ((totalStackProj Qp).naturality f.as.toLoc).inv.toNatTrans.app y = 𝟙 _ := rfl

@[blueprint "_private.HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.scalar_domain_morphism_laws.0.HodgeAtoms.Stack.scalarDomainRestrictionSquare_exists"]
private theorem scalarDomainRestrictionSquare_exists :
    scalarDomainRestrictionSquare (R := R) α := by
  intro T U f a
  rw [CategoryTheory.Functor.map_id]
  exact CategoryTheory.Category.id_comp _ |>.trans <| by
    have h1 : ((((Uₚ).map f).toFunctor ⋙ scalarDomainMorphismApp α U).obj a).iso.hom =
        (X.map f.as.toLoc).toFunctor.map a.iso.hom := by
      change (((Uₚ).map f).toFunctor.obj a).iso.hom = _
      rw [TauCeti.Stack.twoFiberProduct.map_obj_iso']
      change ((scalarProdSnd R X).naturality f.as.toLoc).hom.toNatTrans.app a.fst ≫
          (X.map f.as.toLoc).toFunctor.map a.iso.hom ≫
            ((totalStackProj P).naturality f.as.toLoc).inv.toNatTrans.app a.snd =
        (X.map f.as.toLoc).toFunctor.map a.iso.hom
      rw [scalarProdSnd_naturality_hom_app f a.fst,
        totalStackProj_naturality_inv_app f a.snd]
      exact (Category.id_comp _).trans (Category.comp_id _)
    have h2 : ((scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f).toFunctor).obj a).iso.hom =
        (X.map f.as.toLoc).toFunctor.map a.iso.hom := by
      change (((Uᵩ).map f).toFunctor.obj ((scalarDomainMorphismApp α T).obj a)).iso.hom = _
      rw [TauCeti.Stack.twoFiberProduct.map_obj_iso']
      have hzi : ((scalarDomainMorphismApp α T).obj a).iso.hom = a.iso.hom := rfl
      change ((scalarProdSnd R X).naturality f.as.toLoc).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj a).fst ≫
          (X.map f.as.toLoc).toFunctor.map ((scalarDomainMorphismApp α T).obj a).iso.hom ≫
            ((totalStackProj Q).naturality f.as.toLoc).inv.toNatTrans.app ((scalarDomainMorphismApp α T).obj a).snd =
        (X.map f.as.toLoc).toFunctor.map a.iso.hom
      rw [scalarProdSnd_naturality_hom_app f ((scalarDomainMorphismApp α T).obj a).fst,
        totalStackProj_naturality_inv_app (Qp := Q) f ((scalarDomainMorphismApp α T).obj a).snd,
        hzi]
      exact (Category.id_comp _).trans (Category.comp_id _)
    rw [h1, h2]
    show (X.map f.as.toLoc).toFunctor.map a.iso.hom =
      (X.map f.as.toLoc).toFunctor.map a.iso.hom ≫ 𝟙 _
    exact (Category.comp_id _).symm

/-- For every commutative restriction square, the canonical pullback restriction
comparisons satisfy the naturality predicate in the source scalar action
domain. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.scalar_domain_morphism_laws.0.HodgeAtoms.Stack.scalarDomainRestrictionNaturality_exists"]
private theorem scalarDomainRestrictionNaturality_exists
    (h : scalarDomainRestrictionSquare (R := R) α) :
    scalarDomainRestrictionNaturality (R := R) α h := by
  intro T U f a b k
  apply CategoricalPullback.hom_ext
  · apply Prod.hom_ext
    · exact Subsingleton.elim _ _
    · have eL : ((((Uₚ).map f).toFunctor ⋙ scalarDomainMorphismApp α U).map k ≫
            (scalarDomainRestrictionApp α h f b).hom).fst.2 =
          ((((Uₚ).map f).toFunctor ⋙ scalarDomainMorphismApp α U).map k).fst.2 ≫
            ((scalarDomainRestrictionApp α h f b).hom.fst).2 := rfl
      have eR : ((scalarDomainRestrictionApp α h f a).hom ≫
            (scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f).toFunctor).map k).fst.2 =
          ((scalarDomainRestrictionApp α h f a).hom.fst).2 ≫
            ((scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f).toFunctor).map k).fst.2 := rfl
      rw [eL, eR]
      have hresb : ((scalarDomainRestrictionApp α h f b).hom.fst).2 = 𝟙 _ := rfl
      have hresa : ((scalarDomainRestrictionApp α h f a).hom.fst).2 = 𝟙 _ := rfl
      have step : ((((Uₚ).map f).toFunctor ⋙ scalarDomainMorphismApp α U).map k).fst.2 =
          ((scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f).toFunctor).map k).fst.2 := rfl
      rw [hresb, hresa, step]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  · have key3 : ∀ {a b c : (Uᵩ).obj U} (f : a ⟶ b) (g : b ⟶ c),
        (f ≫ g).snd = f.snd ≫ g.snd := fun f g => rfl
    simp only [key3]
    have hresb : (scalarDomainRestrictionApp α h f b).hom.snd =
        (totalStackMorphismRestrictionApp α f.as.unop b.snd).hom := rfl
    have hresa : (scalarDomainRestrictionApp α h f a).hom.snd =
        (totalStackMorphismRestrictionApp α f.as.unop a.snd).hom := rfl
    have hL : ((((Uₚ).map f).toFunctor ⋙ scalarDomainMorphismApp α U).map k).snd =
        (Pseudofunctor.CoGrothendieck.map
          ((ι X U.as.unop).op.toPseudofunctor.whiskerLeft α)).map
          ((totalStackMap P f.as.unop).map k.snd) := rfl
    have hR : ((scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f).toFunctor).map k).snd =
        (totalStackMap Q f.as.unop).map
          ((Pseudofunctor.CoGrothendieck.map
            ((ι X T.as.unop).op.toPseudofunctor.whiskerLeft α)).map k.snd) := rfl
    rw [hresb, hresa, hL, hR]
    exact totalStackMorphism_restriction_naturality α f.as.unop k.snd

@[blueprint "_private.HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.scalar_domain_morphism_laws.0.HodgeAtoms.Stack.scalarDomainRestrictionIdentityCoherence"]
private theorem scalarDomainRestrictionIdentityCoherence
    (h : scalarDomainRestrictionSquare (R := R) α)
    (hn : scalarDomainRestrictionNaturality (R := R) α h) :
    ∀ T, (scalarDomainRestriction α h hn (𝟙 T)).hom ≫ A T ◁ ((Uᵩ).mapId T).hom =
      ((Uₚ).mapId T).hom ▷ A T ≫ (λ_ (A T)).hom ≫ (ρ_ (A T)).inv := by
  intro T
  ext x
  simp only [scalarDomainRestriction, Cat.Hom.isoMk_hom, Cat.Hom.toNatTrans_comp,
    NatTrans.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Functor.toCatHom_toFunctor,
    Cat.leftUnitor_hom_toNatTrans, Cat.rightUnitor_inv_toNatTrans,
    Functor.leftUnitor_hom_app, Functor.rightUnitor_inv_app, NatTrans.toCatHom₂_toNatTrans]
  apply CategoricalPullback.hom_ext
  · -- hₗ: the first components agree, first in `Discrete`, then in `X.obj T`
    apply Prod.hom_ext
    · exact Subsingleton.elim _ _
    · have eAB : ((NatIso.ofComponents (scalarDomainRestrictionApp α h (𝟙 T)) (hn (𝟙 T))).hom.app x ≫
          ((Uᵩ).mapId T).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj x)).fst =
        ((NatIso.ofComponents (scalarDomainRestrictionApp α h (𝟙 T)) (hn (𝟙 T))).hom.app x).fst ≫
          (((Uᵩ).mapId T).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj x)).fst := rfl
      have eCD : ((scalarDomainMorphismApp α T).map
          (((Uₚ).mapId T).hom.toNatTrans.app x) ≫
          𝟙 ((scalarDomainMorphismApp α T).obj x) ≫
            𝟙 ((scalarDomainMorphismApp α T).obj x)).fst =
        ((scalarDomainMorphismApp α T).map
          (((Uₚ).mapId T).hom.toNatTrans.app x)).fst ≫
            (𝟙 ((scalarDomainMorphismApp α T).obj x) : _ ⟶ _).fst ≫
              (𝟙 ((scalarDomainMorphismApp α T).obj x) : _ ⟶ _).fst := rfl
      rw [eAB, eCD]
      have e2L : (((NatIso.ofComponents (scalarDomainRestrictionApp α h (𝟙 T)) (hn (𝟙 T))).hom.app x).fst ≫
          (((Uᵩ).mapId T).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj x)).fst : _ ⟶ _).2 =
        ((NatIso.ofComponents (scalarDomainRestrictionApp α h (𝟙 T)) (hn (𝟙 T))).hom.app x).fst.2 ≫
          (((Uᵩ).mapId T).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj x)).fst.2 := rfl
      have e2R : (((scalarDomainMorphismApp α T).map
          (((Uₚ).mapId T).hom.toNatTrans.app x)).fst ≫
          (𝟙 ((scalarDomainMorphismApp α T).obj x) : _ ⟶ _).fst ≫
            (𝟙 ((scalarDomainMorphismApp α T).obj x) : _ ⟶ _).fst : _ ⟶ _).2 =
        ((scalarDomainMorphismApp α T).map
          (((Uₚ).mapId T).hom.toNatTrans.app x)).fst.2 ≫
            (𝟙 ((scalarDomainMorphismApp α T).obj x) : _ ⟶ _).fst.2 ≫
              (𝟙 ((scalarDomainMorphismApp α T).obj x) : _ ⟶ _).fst.2 := rfl
      rw [e2L, e2R]
      have hres : ((NatIso.ofComponents (scalarDomainRestrictionApp α h (𝟙 T)) (hn (𝟙 T))).hom.app x).fst.2 =
          𝟙 _ := rfl
      have hA : ((scalarDomainMorphismApp α T).map (((Uₚ).mapId T).hom.toNatTrans.app x)).fst.2 =
          (((Uₚ).mapId T).hom.toNatTrans.app x).fst.2 := rfl
      set_option backward.isDefEq.respectTransparency false in
      have h1y : (𝟙 ((scalarDomainMorphismApp α T).obj x) : _ ⟶ _).fst.2 =
          𝟙 (((scalarDomainMorphismApp α T).obj x).fst.2) := rfl
      set_option backward.isDefEq.respectTransparency false in
      have step3 : (((Uᵩ).mapId T).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj x)).fst.2 =
          (((Uₚ).mapId T).hom.toNatTrans.app x).fst.2 := rfl
      rw [hres, Category.id_comp, hA, h1y, step3]
      simp
  · -- hᵣ: the second components agree; this is `totalStackMorphism_restriction_id_app`
    have key3 : ∀ {a b c : (Uᵩ).obj T} (f : a ⟶ b) (g : b ⟶ c),
        (f ≫ g).snd = f.snd ≫ g.snd := fun f g => rfl
    simp only [key3]
    have hres : ((NatIso.ofComponents (scalarDomainRestrictionApp α h (𝟙 T)) (hn (𝟙 T))).hom.app x).snd =
        (totalStackMorphismRestrictionApp α ((𝟙 T : T ⟶ T).as.unop) x.snd).hom := rfl
    have hA : ((scalarDomainMorphismApp α T).map (((Uₚ).mapId T).hom.toNatTrans.app x)).snd =
        (Pseudofunctor.CoGrothendieck.map ((ι X T.as.unop).op.toPseudofunctor.whiskerLeft α)).map
          (((Uₚ).mapId T).hom.toNatTrans.app x).snd := rfl
    have h1y : (𝟙 ((scalarDomainMorphismApp α T).obj x) : _ ⟶ _).snd =
        𝟙 (((scalarDomainMorphismApp α T).obj x).snd) := rfl
    have hmapIdP0 := (twoFibreProductMapId_app.{w, w + 1} (scalarProdSnd R X) (totalStackProj P) T.as x).2.1
    have hmapIdQ0 := (twoFibreProductMapId_app.{w, w + 1} (scalarProdSnd R X) (totalStackProj Q) T.as
      ((scalarDomainMorphismApp α T).obj x)).2.1
    have hmapIdP : (((Uₚ).mapId T).hom.toNatTrans.app x).snd =
        totalStackMapIdHom P T.as.unop x.snd := hmapIdP0
    have hmapIdQ : (((Uᵩ).mapId T).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj x)).snd =
        totalStackMapIdHom Q T.as.unop (((scalarDomainMorphismApp α T).obj x).snd) := hmapIdQ0
    simp only [hres, hA, h1y, Category.comp_id, hmapIdP, hmapIdQ]
    exact (totalStackMorphism_restriction_id_app α x.snd).trans (Category.comp_id _).symm

private lemma scalarDomainRestrictionCompositionCoherence_sndAux
    (h : scalarDomainRestrictionSquare (R := R) α)
    (hn : scalarDomainRestrictionNaturality (R := R) α h)
    {T U V : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U) (g : U ⟶ V)
    (e : (D(P)).obj T) :
    ((NatIso.ofComponents (scalarDomainRestrictionApp α h (f ≫ g)) (hn (f ≫ g))).hom.app e ≫
        ((Uᵩ).mapComp f g).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj e)).snd =
      ((scalarDomainMorphismApp α V).map
          (((Uₚ).mapComp f g).hom.toNatTrans.app e) ≫
        𝟙 _ ≫
          (NatIso.ofComponents (scalarDomainRestrictionApp α h g) (hn g)).hom.app
              (((Uₚ).map f).toFunctor.obj e) ≫
            𝟙 _ ≫
              ((Uᵩ).map g).toFunctor.map
                  ((NatIso.ofComponents (scalarDomainRestrictionApp α h f) (hn f)).hom.app e) ≫
                𝟙 _).snd := by
  have key3 : ∀ {a b c : (Uᵩ).obj V} (f : a ⟶ b) (g : b ⟶ c),
      (f ≫ g).snd = f.snd ≫ g.snd := fun f g => rfl
  simp only [key3]
  have hres : ((NatIso.ofComponents (scalarDomainRestrictionApp α h (f ≫ g)) (hn (f ≫ g))).hom.app e).snd =
      (totalStackMorphismRestrictionApp α ((f ≫ g).as.unop) e.snd).hom := rfl
  have hA : ((scalarDomainMorphismApp α V).map (((Uₚ).mapComp f g).hom.toNatTrans.app e)).snd =
      (Pseudofunctor.CoGrothendieck.map ((ι X V.as.unop).op.toPseudofunctor.whiskerLeft α)).map
        (((Uₚ).mapComp f g).hom.toNatTrans.app e).snd := rfl
  have hmapCompP0 := (twoFibreProductMapComp_app.{w, w + 1} (scalarProdSnd R X) (totalStackProj P)
    f.as g.as e).2.1
  have hmapCompQ0 := (twoFibreProductMapComp_app.{w, w + 1} (scalarProdSnd R X) (totalStackProj Q)
    f.as g.as ((scalarDomainMorphismApp α T).obj e)).2.1
  have hmapCompP : (((Uₚ).mapComp f g).hom.toNatTrans.app e).snd =
      totalStackMapCompHom P f.as.unop g.as.unop e.snd := hmapCompP0
  have hmapCompQ : (((Uᵩ).mapComp f g).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj e)).snd =
      totalStackMapCompHom Q f.as.unop g.as.unop ((scalarDomainMorphismApp α T).obj e).snd := hmapCompQ0
  set_option backward.isDefEq.respectTransparency false in
  have h1y1 : (𝟙 ((((Uₚ).map f).toFunctor ⋙ ((Uₚ).map g).toFunctor) ⋙ scalarDomainMorphismApp α V).obj e : _ ⟶ _).snd = 𝟙 (((((Uₚ).map f).toFunctor ⋙ ((Uₚ).map g).toFunctor) ⋙ scalarDomainMorphismApp α V).obj e).snd := rfl
  set_option backward.isDefEq.respectTransparency false in
  have h1y2 : (𝟙 ((((Uₚ).map f).toFunctor ⋙ scalarDomainMorphismApp α U ⋙ ((Uᵩ).map g).toFunctor).obj e) : _ ⟶ _).snd = 𝟙 (((((Uₚ).map f).toFunctor ⋙ scalarDomainMorphismApp α U ⋙ ((Uᵩ).map g).toFunctor).obj e)).snd := rfl
  set_option backward.isDefEq.respectTransparency false in
  have h1y3 : (𝟙 ((scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f).toFunctor) ⋙ ((Uᵩ).map g).toFunctor).obj e : _ ⟶ _).snd = 𝟙 (((scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f).toFunctor) ⋙ ((Uᵩ).map g).toFunctor).obj e).snd := rfl
  have hpg : ((NatIso.ofComponents (scalarDomainRestrictionApp α h g) (hn g)).hom.app
      (((Uₚ).map f).toFunctor.obj e)).snd =
    (totalStackMorphismRestrictionApp α g.as.unop ((totalStackMap P f.as.unop).obj e.snd)).hom := rfl
  have hmg : (((Uᵩ).map g).toFunctor.map
      ((NatIso.ofComponents (scalarDomainRestrictionApp α h f) (hn f)).hom.app e) : _ ⟶ _).snd =
    (totalStackMap Q g.as.unop).map
      ((totalStackMorphismRestrictionApp α f.as.unop e.snd).hom) := rfl
  simp only [hres, hA, h1y1, h1y2, h1y3, Category.comp_id, Category.id_comp, hmapCompP, hmapCompQ, hpg,
    hmg, LocallyDiscrete.comp_as, unop_comp]
  simp
  exact totalStackMorphism_restriction_comp_app α f.as.unop g.as.unop e.snd

@[blueprint "_private.HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.scalar_domain_morphism_laws.0.HodgeAtoms.Stack.scalarDomainRestrictionCompositionCoherence"]
private theorem scalarDomainRestrictionCompositionCoherence
    (h : scalarDomainRestrictionSquare (R := R) α)
    (hn : scalarDomainRestrictionNaturality (R := R) α h) :
    ∀ {T U V} (f : T ⟶ U) (g : U ⟶ V),
      (scalarDomainRestriction α h hn (f ≫ g)).hom ≫ A T ◁ ((Uᵩ).mapComp f g).hom =
        ((Uₚ).mapComp f g).hom ▷ A V ≫ (α_ _ _ _).hom ≫
          (Uₚ).map f ◁ (scalarDomainRestriction α h hn g).hom ≫
            (α_ _ _ _).inv ≫ (scalarDomainRestriction α h hn f).hom ▷ (Uᵩ).map g ≫
              (α_ _ _ _).hom := by
  intro T U V f g
  ext x
  simp only [scalarDomainRestriction, Cat.Hom.isoMk_hom, Cat.Hom.toNatTrans_comp,
    NatTrans.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app, Functor.toCatHom_toFunctor,
    Cat.associator_hom_toNatTrans, Cat.associator_inv_toNatTrans,
    Functor.associator_hom_app, Functor.associator_inv_app, NatTrans.toCatHom₂_toNatTrans]
  apply CategoricalPullback.hom_ext
  · -- hₗ: the first components agree, first in `Discrete`, then in `X.obj T`
    apply Prod.hom_ext
    · exact Subsingleton.elim _ _
    · have eAB : ((NatIso.ofComponents (scalarDomainRestrictionApp α h (f ≫ g)) (hn (f ≫ g))).hom.app x ≫
          ((Uᵩ).mapComp f g).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj x)).fst =
        ((NatIso.ofComponents (scalarDomainRestrictionApp α h (f ≫ g)) (hn (f ≫ g))).hom.app x).fst ≫
          (((Uᵩ).mapComp f g).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj x)).fst := rfl
      simp only [eAB]
      have e2L : (((NatIso.ofComponents (scalarDomainRestrictionApp α h (f ≫ g)) (hn (f ≫ g))).hom.app x).fst ≫
          (((Uᵩ).mapComp f g).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj x)).fst : _ ⟶ _).2 =
        ((NatIso.ofComponents (scalarDomainRestrictionApp α h (f ≫ g)) (hn (f ≫ g))).hom.app x).fst.2 ≫
          (((Uᵩ).mapComp f g).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj x)).fst.2 := rfl
      rw [e2L]
      show (((NatIso.ofComponents (scalarDomainRestrictionApp α h (f ≫ g)) (hn (f ≫ g))).hom.app x).fst.2 ≫
          (((Uᵩ).mapComp f g).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj x)).fst.2) =
        (((scalarDomainMorphismApp α V).map (((Uₚ).mapComp f g).hom.toNatTrans.app x) : _ ⟶ _).fst ≫
            (𝟙 ((((Uₚ).map f).toFunctor ⋙ ((Uₚ).map g).toFunctor) ⋙ scalarDomainMorphismApp α V).obj x : _ ⟶ _).fst ≫
            ((NatIso.ofComponents (scalarDomainRestrictionApp α h g) (hn g)).hom.app (((Uₚ).map f).toFunctor.obj x) : _ ⟶ _).fst ≫
            (𝟙 ((((Uₚ).map f).toFunctor ⋙ scalarDomainMorphismApp α U ⋙ ((Uᵩ).map g).toFunctor).obj x) : _ ⟶ _).fst ≫
            (((Uᵩ).map g).toFunctor.map ((NatIso.ofComponents (scalarDomainRestrictionApp α h f) (hn f)).hom.app x) : _ ⟶ _).fst ≫
            (𝟙 ((scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f).toFunctor) ⋙ ((Uᵩ).map g).toFunctor).obj x : _ ⟶ _).fst : _ ⟶ _).2
      have e2R : (((scalarDomainMorphismApp α V).map (((Uₚ).mapComp f g).hom.toNatTrans.app x) : _ ⟶ _).fst ≫
            (𝟙 ((((Uₚ).map f).toFunctor ⋙ ((Uₚ).map g).toFunctor) ⋙ scalarDomainMorphismApp α V).obj x : _ ⟶ _).fst ≫
            ((NatIso.ofComponents (scalarDomainRestrictionApp α h g) (hn g)).hom.app (((Uₚ).map f).toFunctor.obj x) : _ ⟶ _).fst ≫
            (𝟙 ((((Uₚ).map f).toFunctor ⋙ scalarDomainMorphismApp α U ⋙ ((Uᵩ).map g).toFunctor).obj x) : _ ⟶ _).fst ≫
            (((Uᵩ).map g).toFunctor.map ((NatIso.ofComponents (scalarDomainRestrictionApp α h f) (hn f)).hom.app x) : _ ⟶ _).fst ≫
            (𝟙 ((scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f).toFunctor) ⋙ ((Uᵩ).map g).toFunctor).obj x : _ ⟶ _).fst : _ ⟶ _).2 =
        ((scalarDomainMorphismApp α V).map (((Uₚ).mapComp f g).hom.toNatTrans.app x) : _ ⟶ _).fst.2 ≫
            (𝟙 ((((Uₚ).map f).toFunctor ⋙ ((Uₚ).map g).toFunctor) ⋙ scalarDomainMorphismApp α V).obj x : _ ⟶ _).fst.2 ≫
            ((NatIso.ofComponents (scalarDomainRestrictionApp α h g) (hn g)).hom.app (((Uₚ).map f).toFunctor.obj x) : _ ⟶ _).fst.2 ≫
            (𝟙 ((((Uₚ).map f).toFunctor ⋙ scalarDomainMorphismApp α U ⋙ ((Uᵩ).map g).toFunctor).obj x) : _ ⟶ _).fst.2 ≫
            (((Uᵩ).map g).toFunctor.map ((NatIso.ofComponents (scalarDomainRestrictionApp α h f) (hn f)).hom.app x) : _ ⟶ _).fst.2 ≫
            (𝟙 ((scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f).toFunctor) ⋙ ((Uᵩ).map g).toFunctor).obj x : _ ⟶ _).fst.2 := rfl
      rw [e2R]
      have hres : ((NatIso.ofComponents (scalarDomainRestrictionApp α h (f ≫ g)) (hn (f ≫ g))).hom.app x).fst.2 =
          𝟙 _ := rfl
      have hA : ((scalarDomainMorphismApp α V).map (((Uₚ).mapComp f g).hom.toNatTrans.app x)).fst.2 =
          (((Uₚ).mapComp f g).hom.toNatTrans.app x).fst.2 := rfl
      have happg : ((NatIso.ofComponents (scalarDomainRestrictionApp α h g) (hn g)).hom.app
          (((Uₚ).map f).toFunctor.obj x) : _ ⟶ _).fst.2 = 𝟙 _ := rfl
      have hmapg : (((Uᵩ).map g).toFunctor.map
          ((NatIso.ofComponents (scalarDomainRestrictionApp α h f) (hn f)).hom.app x) : _ ⟶ _).fst.2 =
        𝟙 _ := by
        simp
        change (((scalarProdPseudofunctor R X).map g).toFunctor.map (𝟙 _)).2 = 𝟙 _
        rw [CategoryTheory.Functor.map_id]
        rfl
      set_option backward.isDefEq.respectTransparency false in
      have h1y1 : (𝟙 ((((Uₚ).map f).toFunctor ⋙ ((Uₚ).map g).toFunctor) ⋙ scalarDomainMorphismApp α V).obj x : _ ⟶ _).fst.2 = 𝟙 (((((Uₚ).map f).toFunctor ⋙ ((Uₚ).map g).toFunctor) ⋙ scalarDomainMorphismApp α V).obj x).fst.2 := rfl
      set_option backward.isDefEq.respectTransparency false in
      have h1y2 : (𝟙 ((((Uₚ).map f).toFunctor ⋙ scalarDomainMorphismApp α U ⋙ ((Uᵩ).map g).toFunctor).obj x) : _ ⟶ _).fst.2 = 𝟙 (((((Uₚ).map f).toFunctor ⋙ scalarDomainMorphismApp α U ⋙ ((Uᵩ).map g).toFunctor).obj x)).fst.2 := rfl
      set_option backward.isDefEq.respectTransparency false in
      have h1y3 : (𝟙 ((scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f).toFunctor) ⋙ ((Uᵩ).map g).toFunctor).obj x : _ ⟶ _).fst.2 = 𝟙 (((scalarDomainMorphismApp α T ⋙ ((Uᵩ).map f).toFunctor) ⋙ ((Uᵩ).map g).toFunctor).obj x).fst.2 := rfl
      set_option backward.isDefEq.respectTransparency false in
      have step3 : (((Uᵩ).mapComp f g).hom.toNatTrans.app ((scalarDomainMorphismApp α T).obj x)).fst.2 =
          (((Uₚ).mapComp f g).hom.toNatTrans.app x).fst.2 := rfl
      rw [hres, Category.id_comp, hA, happg, hmapg, h1y1, h1y2, h1y3, step3]
      simp
  · -- hᵣ: the second components agree; this is `totalStackMorphism_restriction_comp_app`
    exact scalarDomainRestrictionCompositionCoherence_sndAux α h hn f g x

set_option backward.isDefEq.respectTransparency false in
/-- The total morphism preserves the projection, and the identity on the scalar
factor and the cartesian-lift cell on the total-stack factor give coherent
restriction isomorphisms for the induced map on the two-fibre products. -/
@[blueprint "scalar_domain_morphism_laws"]
theorem scalarDomainMorphism_laws :
    (totalStackMorphism α ≫ totalStackProj Q = totalStackProj P) ∧
    ∃ (h : scalarDomainRestrictionSquare (R := R) α) (hn : scalarDomainRestrictionNaturality (R := R) α h),
    let n {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U) := scalarDomainRestriction α h hn f
    (∀ T, (n (𝟙 T)).hom ≫ A T ◁ ((Uᵩ).mapId T).hom =
      ((Uₚ).mapId T).hom ▷ A T ≫ (λ_ (A T)).hom ≫ (ρ_ (A T)).inv) ∧
    (∀ {T U V} (f : T ⟶ U) (g : U ⟶ V),
      (n (f ≫ g)).hom ≫ A T ◁ ((Uᵩ).mapComp f g).hom =
        ((Uₚ).mapComp f g).hom ▷ A V ≫ (α_ _ _ _).hom ≫ (Uₚ).map f ◁ (n g).hom ≫
          (α_ _ _ _).inv ≫ (n f).hom ▷ (Uᵩ).map g ≫ (α_ _ _ _).hom) := by
  have hover : totalStackMorphism α ≫ totalStackProj Q = totalStackProj P := by
    exact scalarDomainMorphismProjection α
  have h : scalarDomainRestrictionSquare (R := R) α := by
    exact scalarDomainRestrictionSquare_exists (R := R) α
  have hn : scalarDomainRestrictionNaturality (R := R) α h := by
    exact scalarDomainRestrictionNaturality_exists (R := R) α h
  refine ⟨hover, h, hn, ?_, ?_⟩
  · exact scalarDomainRestrictionIdentityCoherence (R := R) α h hn
  · exact scalarDomainRestrictionCompositionCoherence (R := R) α h hn

set_option backward.isDefEq.respectTransparency false in
/-- The map on the action domain induced by the identity on the scalar factor
and the total-stack morphism on the second factor. -/
def scalarDomainMorphism : D(P) ⟶ D(Q) :=
  let h := (scalarDomainMorphism_laws (R := R) α).2
  { app T := A T
    naturality f := scalarDomainRestriction α h.choose h.choose_spec.choose f
    naturality_naturality := by
      intro _ _ f g θ
      obtain rfl := LocallyDiscrete.eq_of_hom θ
      obtain rfl : θ = 𝟙 _ := Subsingleton.elim _ _
      simp
    naturality_id := h.choose_spec.choose_spec.1
    naturality_comp := h.choose_spec.choose_spec.2 }

end HodgeAtoms.Stack
