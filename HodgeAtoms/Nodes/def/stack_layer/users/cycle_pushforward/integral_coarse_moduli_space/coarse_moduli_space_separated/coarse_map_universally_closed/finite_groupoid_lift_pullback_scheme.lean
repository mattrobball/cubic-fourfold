module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Base change of the representing space of the lifts of a `T`-point of `W0` to `U0`
along the atlas scheme of an étale presentation is a scheme: it is the fibre product
of schemes `π.U ×_{v, U0, tgt} R0`, where `v : π.U ⟶ U0` is the lift to `U0` coming
from the presentation and `R0` is the representing scheme of isomorphic pairs of lifts
to `U0`, with source and target `src, tgt : R0 ⟶ U0`. Indeed, over any test scheme, a
second lift of the same `T`-point is isomorphic in `W0` to the lift `v`, and such an
isomorphism is exactly a point of `R0` with target `v` (Stacks Project, Tag 0DUE,
middle part of the proof). The projection of this fibre product to `π.U` is the base
change of `tgt`, hence finite, flat, locally of finite presentation and surjective
(`tgt` is surjective because `R0` represents identity isomorphisms). -/
@[blueprint "finite_groupoid_lift_pullback_scheme"]
theorem finiteGroupoid_lift_pullback_scheme (W0 : StackInGroupoids.{u}) (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (R0rep : SpaceRep a0 a0) (R0 : Scheme.{u})
    (ε : yoneda.obj R0 ≅ R0rep.space) (src tgt : R0 ⟶ U0)
    (hs : ε.hom ≫ R0rep.toSource = yoneda.map src)
    (ht : ε.hom ≫ R0rep.toBase = yoneda.map tgt)
    (htfin : IsFinite tgt) (htflat : Flat tgt)
    (htlfp : LocallyOfFinitePresentation tgt)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (R : SpaceRep a0 t) (π : EtalePresentation R.space)
    (p : π.U ⟶ T) (hp : yoneda.map p = π.a ≫ R.toBase)
    (v : π.U ⟶ U0) (hv : yoneda.map v = π.a ≫ R.toSource) :
    ∃ e : yoneda.obj (Limits.pullback v tgt) ≅
        Limits.pullback (yoneda.map p) R.toBase,
      e.hom ≫ Limits.pullback.fst (yoneda.map p) R.toBase =
        yoneda.map (Limits.pullback.fst v tgt) ∧
      IsFinite (Limits.pullback.fst v tgt) ∧
      Flat (Limits.pullback.fst v tgt) ∧
      LocallyOfFinitePresentation (Limits.pullback.fst v tgt) ∧
      Surjective (Limits.pullback.fst v tgt) := by
  open CategoryTheory.Limits in
  classical
  -- The identity isomorphism of `a0` gives a section of `src` and `tgt`, so `tgt` is surjective.
  have hsec : ∃ sec : U0 ⟶ R0, sec ≫ tgt = 𝟙 U0 ∧ sec ≫ src = 𝟙 U0 := by
    let c (b : Scheme.{u}ᵒᵖ) (y : b.unop ⟶ U0) :
        CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor :=
      ⟨⟨⟨y⟩⟩, ⟨⟨y⟩⟩, Iso.refl _⟩
    let k : yoneda.obj U0 ⟶ R0rep.space :=
      { app := fun b => TypeCat.ofHom fun y => R0rep.pointOf (c b y)
        naturality := fun {b b'} w => by
          ext y
          change R0rep.pointOf (c b' (w.unop ≫ y)) =
            R0rep.space.map w (R0rep.pointOf (c b y))
          rw [← R0rep.pointOf_restrict]
          apply R0rep.pointOf_eq_iff.mpr
          refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
          have hs := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a0 a0 w (c b y)
          change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 w).obj (c b y)).iso.hom
            = _ at hs
          rw [hs]
          change (a0.app ⟨b'⟩).toFunctor.map (Iso.refl _).hom ≫
              (a0.naturality w.toLoc).hom.toNatTrans.app ⟨⟨y⟩⟩ ≫
                (W0.toSchPseudofunctor.map w.toLoc).toFunctor.map (Iso.refl _).hom ≫
                  (a0.naturality w.toLoc).inv.toNatTrans.app ⟨⟨y⟩⟩ =
            (Iso.refl _).hom ≫ (a0.app ⟨b'⟩).toFunctor.map (Iso.refl _).hom
          simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id,
            Category.id_comp]
          exact (congrArg ((a0.naturality w.toLoc).hom.toNatTrans.app ⟨⟨y⟩⟩ ≫ ·)
            (Category.id_comp _)).trans
            (Cat.Hom.hom_inv_id_toNatTrans_app (a0.naturality w.toLoc) ⟨⟨y⟩⟩) }
    have hkbase : k ≫ R0rep.toBase = 𝟙 _ := by
      ext b y
      change R0rep.toBase.app b (R0rep.pointOf (c b y)) = y
      rw [R0rep.toBase_app]
      obtain ⟨e⟩ := R0rep.pointOf_eq_iff.mp (R0rep.pointOf_objOf (R0rep.pointOf (c b y)))
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U0) e.hom.snd
    have hksource : k ≫ R0rep.toSource = 𝟙 _ := by
      ext b y
      change R0rep.toSource.app b (R0rep.pointOf (c b y)) = y
      rw [R0rep.toSource_app]
      obtain ⟨e⟩ := R0rep.pointOf_eq_iff.mp (R0rep.pointOf_objOf (R0rep.pointOf (c b y)))
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U0) e.hom.fst
    refine ⟨yoneda.preimage (k ≫ ε.inv), ?_, ?_⟩
    · apply yoneda.map_injective
      rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage]
      simp [Category.assoc, ← ht, hkbase]
    · apply yoneda.map_injective
      rw [CategoryTheory.Functor.map_comp, yoneda.map_preimage]
      simp [Category.assoc, ← hs, hksource]
  obtain ⟨sec, hsectgt, -⟩ := hsec
  have hsurj_tgt : Surjective tgt := by
    constructor
    intro y
    refine ⟨sec.base y, ?_⟩
    have hh : (sec ≫ tgt).base y = y := by
      rw [hsectgt]
      rfl
    exact hh
  -- Projections of points of a representing space and of the objects attached to points.
  have hR0TB : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor),
      R0rep.toBase.app b (R0rep.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv b c.snd := by
    intro b c
    rw [R0rep.toBase_app]
    obtain ⟨e⟩ := R0rep.pointOf_eq_iff.mp (R0rep.pointOf_objOf (R0rep.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U0) e.hom.snd
  have hR0TS : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor),
      R0rep.toSource.app b (R0rep.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv b c.fst := by
    intro b c
    rw [R0rep.toSource_app]
    obtain ⟨e⟩ := R0rep.pointOf_eq_iff.mp (R0rep.pointOf_objOf (R0rep.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U0) e.hom.fst
  have hRTB : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      R.toBase.app b (R.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv b c.snd := by
    intro b c
    rw [R.toBase_app]
    obtain ⟨e⟩ := R.pointOf_eq_iff.mp (R.pointOf_objOf (R.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e.hom.snd
  have hRTS : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      R.toSource.app b (R.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv b c.fst := by
    intro b c
    rw [R.toSource_app]
    obtain ⟨e⟩ := R.pointOf_eq_iff.mp (R.pointOf_objOf (R.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U0) e.hom.fst
  have hR0TSobj : ∀ {b : Scheme.{u}ᵒᵖ} (x : R0rep.space.obj b),
      R0rep.toSource.app b x =
        Pseudofunctor.ofPresheaf.objEquiv b (R0rep.objOf x).fst := by
    intro b x
    rw [R0rep.toSource_app, R0rep.objOf_eq]
  have hRTSobj : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b),
      R.toSource.app b x =
        Pseudofunctor.ofPresheaf.objEquiv b (R.objOf x).fst := by
    intro b x
    rw [R.toSource_app, R.objOf_eq]
  have hR0TBobj : ∀ {b : Scheme.{u}ᵒᵖ} (x : R0rep.space.obj b),
      R0rep.toBase.app b x =
        Pseudofunctor.ofPresheaf.objEquiv b (R0rep.objOf x).snd := by
    intro b x
    exact R0rep.toBase_app b x
  have hRTBobj : ∀ {b : Scheme.{u}ᵒᵖ} (x : R.space.obj b),
      R.toBase.app b x =
        Pseudofunctor.ofPresheaf.objEquiv b (R.objOf x).snd := by
    intro b x
    exact R.toBase_app b x
  -- Fibres of a scheme stack are discrete: parallel morphisms are equal.
  have hDisc : ∀ {U : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
      {x y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩} (f g : x ⟶ y), f = g := by
    intro U b x y f g
    have h : ∀ a c : (x.down ⟶ y.down), a = c := fun a c => by cases a; cases c; rfl
    exact h f g
  -- Combining isomorphisms: if `d₁ ≅ d₂` in the self fibre product and `c₁ ≅ c₂` in
  -- `h_U0 ×_{a0, W0, t} h_T` over the same fibre, with `dᵢ.snd = cᵢ.fst`, then the
  -- combined objects `dᵢ ≪≫ cᵢ` are isomorphic.
  have hCombineIso : ∀ {b : Scheme.{u}ᵒᵖ}
      {d₁ d₂ : CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor}
      {c₁ c₂ : CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
      (h₁ : d₁.snd = c₁.fst) (h₂ : d₂.snd = c₂.fst)
      (ed : d₁ ≅ d₂) (ec : c₁ ≅ c₂),
      Nonempty (CategoricalPullback.mk d₁.fst c₁.snd
          (d₁.iso ≪≫ eqToIso (congrArg (a0.app ⟨b⟩).toFunctor.obj h₁) ≪≫ c₁.iso) ≅
        CategoricalPullback.mk d₂.fst c₂.snd
          (d₂.iso ≪≫ eqToIso (congrArg (a0.app ⟨b⟩).toFunctor.obj h₂) ≪≫ c₂.iso)) := by
    intro b d₁ d₂ c₁ c₂ h₁ h₂ ed ec
    have key : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj h₁) ≫
          (a0.app ⟨b⟩).toFunctor.map ec.hom.fst =
        (a0.app ⟨b⟩).toFunctor.map ed.hom.snd ≫
          eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj h₂) := by
      have hdisc : eqToHom h₁ ≫ ec.hom.fst = ed.hom.snd ≫ eqToHom h₂ := hDisc _ _
      have hmap := congrArg (a0.app ⟨b⟩).toFunctor.map hdisc
      simp only [CategoryTheory.Functor.map_comp, eqToHom_map] at hmap
      exact hmap
    have hw1' : ∀ k : (a0.app ⟨b⟩).toFunctor.obj d₂.snd ⟶
          (t.app ⟨b⟩).toFunctor.obj c₂.snd,
        (a0.app ⟨b⟩).toFunctor.map ed.hom.fst ≫ d₂.iso.hom ≫ k =
          d₁.iso.hom ≫ (a0.app ⟨b⟩).toFunctor.map ed.hom.snd ≫ k := by
      intro k
      simp only [← Category.assoc]
      exact congrArg (· ≫ k) ed.hom.w
    have key' : ∀ k : (a0.app ⟨b⟩).toFunctor.obj c₂.fst ⟶
          (t.app ⟨b⟩).toFunctor.obj c₂.snd,
        eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj h₁) ≫
            (a0.app ⟨b⟩).toFunctor.map ec.hom.fst ≫ k =
          (a0.app ⟨b⟩).toFunctor.map ed.hom.snd ≫
            eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj h₂) ≫ k := by
      intro k
      simp only [← Category.assoc]
      exact congrArg (· ≫ k) key
    refine ⟨CategoricalPullback.mkIso (asIso ed.hom.fst) (asIso ec.hom.snd) ?_⟩
    simp only [asIso_hom, Iso.trans_hom, eqToIso.hom, Category.assoc]
    calc (a0.app ⟨b⟩).toFunctor.map ed.hom.fst ≫ d₂.iso.hom ≫
          eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj h₂) ≫ c₂.iso.hom
        = d₁.iso.hom ≫ (a0.app ⟨b⟩).toFunctor.map ed.hom.snd ≫
          eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj h₂) ≫ c₂.iso.hom :=
        hw1' _
      _ = d₁.iso.hom ≫ eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj h₁) ≫
          (a0.app ⟨b⟩).toFunctor.map ec.hom.fst ≫ c₂.iso.hom :=
        congrArg (d₁.iso.hom ≫ ·) (key' _).symm
      _ = d₁.iso.hom ≫ eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj h₁) ≫
          c₁.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map ec.hom.snd :=
        congrArg (d₁.iso.hom ≫ eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj h₁) ≫ ·)
          ec.hom.w
  -- Restriction commutes with combining: restricting the combined object along `u`
  -- is isomorphic to the combination of the restrictions.
  have hRestrictCombine : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
      {d : CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor}
      {c₀ : CategoricalPullback (a0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor}
      (h : d.snd = c₀.fst)
      (hsnd : ((schemeStack U0).toSchPseudofunctor.map u.toLoc).toFunctor.obj d.snd =
        ((schemeStack U0).toSchPseudofunctor.map u.toLoc).toFunctor.obj c₀.fst),
      Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t u).obj
          (CategoricalPullback.mk d.fst c₀.snd
            (d.iso ≪≫ eqToIso (congrArg (a0.app ⟨b⟩).toFunctor.obj h) ≪≫ c₀.iso)) ≅
        CategoricalPullback.mk
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj d).fst
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t u).obj c₀).snd
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj d).iso ≪≫
            eqToIso (congrArg (a0.app ⟨b'⟩).toFunctor.obj hsnd) ≪≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t u).obj c₀).iso)) := by
    intro b b' u d c₀ h hsnd
    have hnat := (a0.naturality u.toLoc).hom.toNatTrans.naturality (eqToHom h)
    simp only [Functor.comp_map, eqToHom_map] at hnat
    have hnat' : ∀ {Z : W0.toSchPseudofunctor.obj ⟨b'⟩}
        (k : (W0.toSchPseudofunctor.map u.toLoc).toFunctor.obj
          ((a0.app ⟨b⟩).toFunctor.obj c₀.fst) ⟶ Z),
        eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj hsnd) ≫
            (a0.naturality u.toLoc).hom.toNatTrans.app c₀.fst ≫ k =
          (a0.naturality u.toLoc).hom.toNatTrans.app d.snd ≫
            eqToHom (congrArg (W0.toSchPseudofunctor.map u.toLoc).toFunctor.obj
              (congrArg (a0.app ⟨b⟩).toFunctor.obj h)) ≫ k := by
      intro Z k
      calc eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj hsnd) ≫
            (a0.naturality u.toLoc).hom.toNatTrans.app c₀.fst ≫ k
          = (eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj hsnd) ≫
              (a0.naturality u.toLoc).hom.toNatTrans.app c₀.fst) ≫ k :=
            (Category.assoc _ _ _).symm
        _ = ((a0.naturality u.toLoc).hom.toNatTrans.app d.snd ≫
              eqToHom (congrArg (W0.toSchPseudofunctor.map u.toLoc).toFunctor.obj
                (congrArg (a0.app ⟨b⟩).toFunctor.obj h))) ≫ k :=
            congrArg (· ≫ k) hnat
        _ = (a0.naturality u.toLoc).hom.toNatTrans.app d.snd ≫
            eqToHom (congrArg (W0.toSchPseudofunctor.map u.toLoc).toFunctor.obj
              (congrArg (a0.app ⟨b⟩).toFunctor.obj h)) ≫ k :=
            Category.assoc _ _ _
    have hkey : ∀ {Z : W0.toSchPseudofunctor.obj ⟨b'⟩}
        (k : (W0.toSchPseudofunctor.map u.toLoc).toFunctor.obj
          ((a0.app ⟨b⟩).toFunctor.obj c₀.fst) ⟶ Z),
        (a0.naturality u.toLoc).inv.toNatTrans.app d.snd ≫
            eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj hsnd) ≫
            (a0.naturality u.toLoc).hom.toNatTrans.app c₀.fst ≫ k =
          eqToHom (congrArg (W0.toSchPseudofunctor.map u.toLoc).toFunctor.obj
            (congrArg (a0.app ⟨b⟩).toFunctor.obj h)) ≫ k := by
      intro Z k
      calc (a0.naturality u.toLoc).inv.toNatTrans.app d.snd ≫
            eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj hsnd) ≫
            (a0.naturality u.toLoc).hom.toNatTrans.app c₀.fst ≫ k
          = (a0.naturality u.toLoc).inv.toNatTrans.app d.snd ≫
            ((a0.naturality u.toLoc).hom.toNatTrans.app d.snd ≫
              eqToHom (congrArg (W0.toSchPseudofunctor.map u.toLoc).toFunctor.obj
                (congrArg (a0.app ⟨b⟩).toFunctor.obj h)) ≫ k) :=
          congrArg ((a0.naturality u.toLoc).inv.toNatTrans.app d.snd ≫ ·) (hnat' k)
        _ = eqToHom (congrArg (W0.toSchPseudofunctor.map u.toLoc).toFunctor.obj
              (congrArg (a0.app ⟨b⟩).toFunctor.obj h)) ≫ k := by
            simp only [← Category.assoc, Cat.Hom.inv_hom_id_toNatTrans_app,
              Category.id_comp]
    have hs_d := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a0 a0 u d
    have hs_c₀ := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a0 t u c₀
    have hs_comb := twoFibreProduct_map_obj_iso_hom.{u, u + 1} a0 t u
      (CategoricalPullback.mk d.fst c₀.snd
        (d.iso ≪≫ eqToIso (congrArg (a0.app ⟨b⟩).toFunctor.obj h) ≪≫ c₀.iso))
    change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj d).iso.hom = _
      at hs_d
    change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t u).obj c₀).iso.hom = _
      at hs_c₀
    change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t u).obj
        (CategoricalPullback.mk d.fst c₀.snd
          (d.iso ≪≫ eqToIso (congrArg (a0.app ⟨b⟩).toFunctor.obj h) ≪≫ c₀.iso))).iso.hom
      = _ at hs_comb
    refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    refine Eq.trans (b := (CategoricalPullback.mk
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj d).fst
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t u).obj c₀).snd
        (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj d).iso ≪≫
          eqToIso (congrArg (a0.app ⟨b'⟩).toFunctor.obj hsnd) ≪≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t u).obj c₀).iso)).iso.hom) ?_ ?_
    · exact (congrArg (· ≫ (CategoricalPullback.mk
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj d).fst
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t u).obj c₀).snd
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj d).iso ≪≫
            eqToIso (congrArg (a0.app ⟨b'⟩).toFunctor.obj hsnd) ≪≫
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t u).obj c₀).iso)).iso.hom)
        (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
    · refine Eq.trans (b := ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 u).obj d).iso.hom ≫
          eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj hsnd) ≫
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t u).obj c₀).iso.hom) ?_ ?_
      · rfl
      refine Eq.trans (b := ((a0.naturality u.toLoc).hom.toNatTrans.app d.fst ≫
            (W0.toSchPseudofunctor.map u.toLoc).toFunctor.map d.iso.hom ≫
            (a0.naturality u.toLoc).inv.toNatTrans.app d.snd) ≫
          eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj hsnd) ≫
          ((a0.naturality u.toLoc).hom.toNatTrans.app c₀.fst ≫
            (W0.toSchPseudofunctor.map u.toLoc).toFunctor.map c₀.iso.hom ≫
            (t.naturality u.toLoc).inv.toNatTrans.app c₀.snd)) ?_ ?_
      · rw [hs_d, hs_c₀]
        rfl
      refine Eq.trans (b := (a0.naturality u.toLoc).hom.toNatTrans.app d.fst ≫
            (W0.toSchPseudofunctor.map u.toLoc).toFunctor.map d.iso.hom ≫
            (a0.naturality u.toLoc).inv.toNatTrans.app d.snd ≫
            eqToHom (congrArg (a0.app ⟨b'⟩).toFunctor.obj hsnd) ≫
            (a0.naturality u.toLoc).hom.toNatTrans.app c₀.fst ≫
            (W0.toSchPseudofunctor.map u.toLoc).toFunctor.map c₀.iso.hom ≫
            (t.naturality u.toLoc).inv.toNatTrans.app c₀.snd) ?_ ?_
      · exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
      refine Eq.trans (b := (a0.naturality u.toLoc).hom.toNatTrans.app d.fst ≫
            (W0.toSchPseudofunctor.map u.toLoc).toFunctor.map d.iso.hom ≫
            eqToHom (congrArg (W0.toSchPseudofunctor.map u.toLoc).toFunctor.obj
              (congrArg (a0.app ⟨b⟩).toFunctor.obj h)) ≫
            (W0.toSchPseudofunctor.map u.toLoc).toFunctor.map c₀.iso.hom ≫
            (t.naturality u.toLoc).inv.toNatTrans.app c₀.snd) ?_ ?_
      · exact congrArg ((a0.naturality u.toLoc).hom.toNatTrans.app d.fst ≫
            (W0.toSchPseudofunctor.map u.toLoc).toFunctor.map d.iso.hom ≫ ·)
          (hkey ((W0.toSchPseudofunctor.map u.toLoc).toFunctor.map c₀.iso.hom ≫
            (t.naturality u.toLoc).inv.toNatTrans.app c₀.snd))
      rw [hs_comb]
      simp only [CategoryTheory.Functor.map_comp, Iso.trans_hom, eqToIso.hom, eqToHom_map,
        Category.assoc, Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
      exact (Category.comp_id _).symm.trans
        (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).symm
  -- The second component of the `R0rep` point of `z ≫ snd` is the first component of
  -- the `R` point of `z ≫ fst`, both being `z ≫ fst ≫ v = z ≫ snd ≫ tgt`.
  have hsndOf : ∀ {b : Scheme.{u}ᵒᵖ} (z : b.unop ⟶ Limits.pullback v tgt),
      (R0rep.objOf (ε.hom.app b (z ≫ Limits.pullback.snd v tgt))).snd =
        (R.objOf (π.a.app b (z ≫ Limits.pullback.fst v tgt))).fst := by
    intro b z
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U0) b).injective
    rw [← hR0TBobj, ← hRTSobj]
    have h1 : R0rep.toBase.app b (ε.hom.app b (z ≫ Limits.pullback.snd v tgt)) =
        (z ≫ Limits.pullback.snd v tgt) ≫ tgt := by
      show R0rep.toBase.app b (ε.hom.app b (z ≫ Limits.pullback.snd v tgt)) =
        (yoneda.map tgt).app b (z ≫ Limits.pullback.snd v tgt)
      rw [← ht]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    have h2 : R.toSource.app b (π.a.app b (z ≫ Limits.pullback.fst v tgt)) =
        (z ≫ Limits.pullback.fst v tgt) ≫ v := by
      show R.toSource.app b (π.a.app b (z ≫ Limits.pullback.fst v tgt)) =
        (yoneda.map v).app b (z ≫ Limits.pullback.fst v tgt)
      rw [hv]
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [h1, h2, Category.assoc, Category.assoc, Limits.pullback.condition]
  -- The map from the functor of points of the scheme pullback to `R.space`, defined by
  -- its universal point via the Yoneda lemma.
  have hsndP : (R0rep.objOf (ε.hom.app (op (Limits.pullback v tgt))
        (Limits.pullback.snd v tgt))).snd =
      (R.objOf (π.a.app (op (Limits.pullback v tgt))
        (Limits.pullback.fst v tgt))).fst := by
    simpa using hsndOf (b := op (Limits.pullback v tgt)) (𝟙 (Limits.pullback v tgt))
  let Φ : yoneda.obj (Limits.pullback v tgt) ⟶ R.space :=
    yonedaEquiv.symm (R.pointOf (CategoricalPullback.mk
      (R0rep.objOf (ε.hom.app (op (Limits.pullback v tgt))
        (Limits.pullback.snd v tgt))).fst
      (R.objOf (π.a.app (op (Limits.pullback v tgt))
        (Limits.pullback.fst v tgt))).snd
      ((R0rep.objOf (ε.hom.app (op (Limits.pullback v tgt))
          (Limits.pullback.snd v tgt))).iso ≪≫
        eqToIso (congrArg (a0.app ⟨op (Limits.pullback v tgt)⟩).toFunctor.obj hsndP) ≪≫
        (R.objOf (π.a.app (op (Limits.pullback v tgt))
          (Limits.pullback.fst v tgt))).iso)))
  -- The value of `Φ` at a point `z` is the combined point of `z ≫ snd` and `z ≫ fst`.
  have hPhi : ∀ {b : Scheme.{u}ᵒᵖ} (z : b.unop ⟶ Limits.pullback v tgt),
      Φ.app b z = R.pointOf (CategoricalPullback.mk
        (R0rep.objOf (ε.hom.app b (z ≫ Limits.pullback.snd v tgt))).fst
        (R.objOf (π.a.app b (z ≫ Limits.pullback.fst v tgt))).snd
        ((R0rep.objOf (ε.hom.app b (z ≫ Limits.pullback.snd v tgt))).iso ≪≫
          eqToIso (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z)) ≪≫
          (R.objOf (π.a.app b (z ≫ Limits.pullback.fst v tgt))).iso)) := by
    intro b z
    have hformula : Φ.app b z =
        R.space.map z.op (R.pointOf (CategoricalPullback.mk
          (R0rep.objOf (ε.hom.app (op (Limits.pullback v tgt))
            (Limits.pullback.snd v tgt))).fst
          (R.objOf (π.a.app (op (Limits.pullback v tgt))
            (Limits.pullback.fst v tgt))).snd
          ((R0rep.objOf (ε.hom.app (op (Limits.pullback v tgt))
              (Limits.pullback.snd v tgt))).iso ≪≫
            eqToIso (congrArg (a0.app ⟨op (Limits.pullback v tgt)⟩).toFunctor.obj hsndP) ≪≫
            (R.objOf (π.a.app (op (Limits.pullback v tgt))
              (Limits.pullback.fst v tgt))).iso))) := by
      show (yonedaEquiv.symm _).app b z = _
      rw [yonedaEquiv_symm_app]
      rfl
    have hsnd_restr : ((schemeStack U0).toSchPseudofunctor.map z.op.toLoc).toFunctor.obj
          (R0rep.objOf (ε.hom.app (op (Limits.pullback v tgt))
            (Limits.pullback.snd v tgt))).snd =
        ((schemeStack U0).toSchPseudofunctor.map z.op.toLoc).toFunctor.obj
          (R.objOf (π.a.app (op (Limits.pullback v tgt))
            (Limits.pullback.fst v tgt))).fst :=
      congrArg _ hsndP
    have hpt0 : ε.hom.app b (z ≫ Limits.pullback.snd v tgt) =
        R0rep.space.map z.op (ε.hom.app (op (Limits.pullback v tgt))
          (Limits.pullback.snd v tgt)) := by
      have h2 := ConcreteCategory.congr_hom (ε.hom.naturality z.op)
        (Limits.pullback.snd v tgt)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h2
      exact h2
    have hpt1 : π.a.app b (z ≫ Limits.pullback.fst v tgt) =
        R.space.map z.op (π.a.app (op (Limits.pullback v tgt))
          (Limits.pullback.fst v tgt)) := by
      have h2 := ConcreteCategory.congr_hom (π.a.naturality z.op)
        (Limits.pullback.fst v tgt)
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h2
      exact h2
    have ed0 : R0rep.objOf (R0rep.space.map z.op
          (ε.hom.app (op (Limits.pullback v tgt)) (Limits.pullback.snd v tgt))) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 z.op).obj
          (R0rep.objOf (ε.hom.app (op (Limits.pullback v tgt))
            (Limits.pullback.snd v tgt))) :=
      (R0rep.naturality z.op).app
        (show ULift.{u + 1} (Discrete (R0rep.space.obj (op (Limits.pullback v tgt))))
          from ⟨⟨ε.hom.app (op (Limits.pullback v tgt)) (Limits.pullback.snd v tgt)⟩⟩)
    have ed : (R0rep.objOf (ε.hom.app b (z ≫ Limits.pullback.snd v tgt))) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 a0 z.op).obj
          (R0rep.objOf (ε.hom.app (op (Limits.pullback v tgt))
            (Limits.pullback.snd v tgt))) :=
      eqToIso (congrArg R0rep.objOf hpt0) ≪≫ ed0
    have ec0 : R.objOf (R.space.map z.op
          (π.a.app (op (Limits.pullback v tgt)) (Limits.pullback.fst v tgt))) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t z.op).obj
          (R.objOf (π.a.app (op (Limits.pullback v tgt))
            (Limits.pullback.fst v tgt))) :=
      (R.naturality z.op).app
        (show ULift.{u + 1} (Discrete (R.space.obj (op (Limits.pullback v tgt))))
          from ⟨⟨π.a.app (op (Limits.pullback v tgt)) (Limits.pullback.fst v tgt)⟩⟩)
    have ec : (R.objOf (π.a.app b (z ≫ Limits.pullback.fst v tgt))) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a0 t z.op).obj
          (R.objOf (π.a.app (op (Limits.pullback v tgt))
            (Limits.pullback.fst v tgt))) :=
      eqToIso (congrArg R.objOf hpt1) ≪≫ ec0
    obtain ⟨erestr⟩ := hRestrictCombine z.op hsndP hsnd_restr
    obtain ⟨ecomb⟩ := hCombineIso (hsndOf z) hsnd_restr ed ec
    rw [hformula, ← R.pointOf_restrict]
    exact R.pointOf_eq_iff.mpr ⟨erestr ≪≫ ecomb.symm⟩
  have hPhiBase : Φ ≫ R.toBase =
      yoneda.map (Limits.pullback.fst v tgt) ≫ yoneda.map p := by
    ext b z
    show R.toBase.app b (Φ.app b z) = (z ≫ Limits.pullback.fst v tgt) ≫ p
    rw [hPhi z, hRTB, ← hRTBobj]
    show R.toBase.app b (π.a.app b (z ≫ Limits.pullback.fst v tgt)) =
      (z ≫ Limits.pullback.fst v tgt) ≫ p
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← hp]
    rfl
  have hΦ : IsPullback Φ (yoneda.map (Limits.pullback.fst v tgt)) R.toBase
      (yoneda.map p) := by
    apply IsPullback.of_forall_isPullback_app
    intro b
    rw [Types.isPullback_iff]
    refine ⟨congr_app hPhiBase b, ?_, ?_⟩
    · intro z₁ z₂ hzz
      obtain ⟨h1, h2⟩ := hzz
      have hw : z₁ ≫ Limits.pullback.fst v tgt = z₂ ≫ Limits.pullback.fst v tgt := h2
      suffices hsnd : z₁ ≫ Limits.pullback.snd v tgt =
          z₂ ≫ Limits.pullback.snd v tgt by
        apply Limits.pullback.hom_ext <;> assumption
      rw [hPhi z₁, hPhi z₂] at h1
      obtain ⟨e⟩ := R.pointOf_eq_iff.mp h1
      have hC : R.objOf (π.a.app b (z₁ ≫ Limits.pullback.fst v tgt)) =
          R.objOf (π.a.app b (z₂ ≫ Limits.pullback.fst v tgt)) :=
        congrArg R.objOf (congrArg (π.a.app b) hw)
      have hD12snd : (R0rep.objOf (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt))).snd =
          (R0rep.objOf (ε.hom.app b (z₂ ≫ Limits.pullback.snd v tgt))).snd := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U0) b).injective
        rw [← hR0TBobj, ← hR0TBobj]
        have e1 : R0rep.toBase.app b (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt)) =
            (z₁ ≫ Limits.pullback.snd v tgt) ≫ tgt := by
          show R0rep.toBase.app b (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt)) =
            (yoneda.map tgt).app b (z₁ ≫ Limits.pullback.snd v tgt)
          rw [← ht]
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
        have e2 : R0rep.toBase.app b (ε.hom.app b (z₂ ≫ Limits.pullback.snd v tgt)) =
            (z₂ ≫ Limits.pullback.snd v tgt) ≫ tgt := by
          show R0rep.toBase.app b (ε.hom.app b (z₂ ≫ Limits.pullback.snd v tgt)) =
            (yoneda.map tgt).app b (z₂ ≫ Limits.pullback.snd v tgt)
          rw [← ht]
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
        rw [e1, e2, Category.assoc, Category.assoc, ← Limits.pullback.condition,
          ← Category.assoc, ← Category.assoc, hw]
      have he_snd : e.hom.snd = (eqToIso hC).hom.snd := hDisc _ _
      have hCw := (eqToIso hC).hom.w
      have hw_e := e.hom.w
      simp only [Iso.trans_hom, eqToIso.hom] at hw_e
      rw [he_snd] at hw_e
      have hstep : (a0.app ⟨b⟩).toFunctor.map e.hom.fst ≫
            (R0rep.objOf (ε.hom.app b (z₂ ≫ Limits.pullback.snd v tgt))).iso.hom ≫
            eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₂)) =
          (R0rep.objOf (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt))).iso.hom ≫
            eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₁)) ≫
            (a0.app ⟨b⟩).toFunctor.map (eqToIso hC).hom.fst := by
        apply (cancel_mono (R.objOf (π.a.app b (z₂ ≫ Limits.pullback.fst v tgt))).iso.hom).mp
        calc ((a0.app ⟨b⟩).toFunctor.map e.hom.fst ≫
              (R0rep.objOf (ε.hom.app b (z₂ ≫ Limits.pullback.snd v tgt))).iso.hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₂))) ≫
              (R.objOf (π.a.app b (z₂ ≫ Limits.pullback.fst v tgt))).iso.hom
            = (a0.app ⟨b⟩).toFunctor.map e.hom.fst ≫
              (R0rep.objOf (ε.hom.app b (z₂ ≫ Limits.pullback.snd v tgt))).iso.hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₂)) ≫
              (R.objOf (π.a.app b (z₂ ≫ Limits.pullback.fst v tgt))).iso.hom :=
            (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
          _ = ((R0rep.objOf (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt))).iso.hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₁)) ≫
              (R.objOf (π.a.app b (z₁ ≫ Limits.pullback.fst v tgt))).iso.hom) ≫
              (t.app ⟨b⟩).toFunctor.map (eqToIso hC).hom.snd :=
            hw_e
          _ = (R0rep.objOf (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt))).iso.hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₁)) ≫
              ((a0.app ⟨b⟩).toFunctor.map (eqToIso hC).hom.fst ≫
                (R.objOf (π.a.app b (z₂ ≫ Limits.pullback.fst v tgt))).iso.hom) := by
              exact (Category.assoc _ _ _).trans
                ((congrArg ((R0rep.objOf (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt))).iso.hom ≫ ·)
                  (Category.assoc _ _ _)).trans
                  (congrArg ((R0rep.objOf (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt))).iso.hom ≫
                    eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₁)) ≫ ·)
                    hCw.symm))
          _ = ((R0rep.objOf (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt))).iso.hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₁)) ≫
              (a0.app ⟨b⟩).toFunctor.map (eqToIso hC).hom.fst) ≫
              (R.objOf (π.a.app b (z₂ ≫ Limits.pullback.fst v tgt))).iso.hom := by
              simp only [Category.assoc]
      have hstep2 : eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₁)) ≫
            (a0.app ⟨b⟩).toFunctor.map (eqToIso hC).hom.fst =
          eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj hD12snd) ≫
            eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₂)) := by
        have hdisc : eqToHom (hsndOf z₁) ≫ (eqToIso hC).hom.fst =
            eqToHom hD12snd ≫ eqToHom (hsndOf z₂) := hDisc _ _
        have hmap := congrArg (a0.app ⟨b⟩).toFunctor.map hdisc
        simp only [CategoryTheory.Functor.map_comp, eqToHom_map] at hmap
        exact hmap
      have hDiso : Nonempty ((R0rep.objOf (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt))) ≅
          (R0rep.objOf (ε.hom.app b (z₂ ≫ Limits.pullback.snd v tgt)))) := by
        refine ⟨CategoricalPullback.mkIso (asIso e.hom.fst) (eqToIso hD12snd) ?_⟩
        simp only [asIso_hom, eqToIso.hom, eqToHom_map]
        refine (cancel_mono
          (eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₂)))).mp ?_
        exact calc ((a0.app ⟨b⟩).toFunctor.map e.hom.fst ≫
              (R0rep.objOf (ε.hom.app b (z₂ ≫ Limits.pullback.snd v tgt))).iso.hom) ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₂))
            = (R0rep.objOf (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt))).iso.hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₁)) ≫
              (a0.app ⟨b⟩).toFunctor.map (eqToIso hC).hom.fst :=
            (Category.assoc _ _ _).trans hstep
          _ = (R0rep.objOf (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt))).iso.hom ≫
              (eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj hD12snd) ≫
                eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₂))) :=
            congrArg ((R0rep.objOf (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt))).iso.hom ≫ ·)
              hstep2
          _ = ((R0rep.objOf (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt))).iso.hom ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj hD12snd)) ≫
              eqToHom (congrArg (a0.app ⟨b⟩).toFunctor.obj (hsndOf z₂)) :=
            (Category.assoc _ _ _).symm
      obtain ⟨eD⟩ := hDiso
      have hptD : ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt) =
          ε.hom.app b (z₂ ≫ Limits.pullback.snd v tgt) := by
        have h1 := R0rep.pointOf_eq_iff.mpr ⟨eD⟩
        rwa [R0rep.pointOf_objOf, R0rep.pointOf_objOf] at h1
      have h1 : ε.inv.app b (ε.hom.app b (z₁ ≫ Limits.pullback.snd v tgt)) =
          z₁ ≫ Limits.pullback.snd v tgt := by
        have hh := NatTrans.congr_app ε.hom_inv_id b
        have h2 : (ε.hom ≫ ε.inv).app b (z₁ ≫ Limits.pullback.snd v tgt) =
            z₁ ≫ Limits.pullback.snd v tgt := by
          rw [hh]
          rfl
        simpa using h2
      have h2 : ε.inv.app b (ε.hom.app b (z₂ ≫ Limits.pullback.snd v tgt)) =
          z₂ ≫ Limits.pullback.snd v tgt := by
        have hh := NatTrans.congr_app ε.hom_inv_id b
        have h3 : (ε.hom ≫ ε.inv).app b (z₂ ≫ Limits.pullback.snd v tgt) =
            z₂ ≫ Limits.pullback.snd v tgt := by
          rw [hh]
          rfl
        simpa using h3
      have h3 := congrArg (ε.inv.app b) hptD
      rwa [h1, h2] at h3
    · intro x w hwx
      have hwp : R.toBase.app b x = w ≫ p := hwx
      have hsnd_eq : (R.objOf x).snd = (R.objOf (π.a.app b w)).snd := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective
        rw [← hRTBobj, ← hRTBobj, hwp]
        show w ≫ p = R.toBase.app b (π.a.app b w)
        have e1 : R.toBase.app b (π.a.app b w) = (yoneda.map p).app b w := by
          rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← hp]
        rw [e1]
        rfl
      let d : CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor :=
        CategoricalPullback.mk (R.objOf x).fst (R.objOf (π.a.app b w)).fst
          ((R.objOf x).iso ≪≫ eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj hsnd_eq) ≪≫
            (R.objOf (π.a.app b w)).iso.symm)
      let r : b.unop ⟶ R0 := ε.inv.app b (R0rep.pointOf d)
      have hrε : ε.hom.app b r = R0rep.pointOf d := by
        show ε.hom.app b (ε.inv.app b (R0rep.pointOf d)) = R0rep.pointOf d
        have hh := ConcreteCategory.congr_hom (NatTrans.congr_app ε.inv_hom_id b)
          (R0rep.pointOf d)
        simpa using hh
      have hr_tgt : r ≫ tgt = w ≫ v := by
        have e1 : (yoneda.map tgt).app b r = w ≫ v := by
          show (yoneda.map tgt).app b r = w ≫ v
          rw [← ht]
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
          rw [hrε, hR0TB]
          show Pseudofunctor.ofPresheaf.objEquiv b (R.objOf (π.a.app b w)).fst = w ≫ v
          rw [← hRTSobj]
          show R.toSource.app b (π.a.app b w) = w ≫ v
          rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ← hv]
          rfl
        exact e1
      refine ⟨Limits.pullback.lift w r hr_tgt.symm, ?_, ?_⟩
      · rw [hPhi, ← R.pointOf_objOf x]
        apply R.pointOf_eq_iff.mpr
        obtain ⟨ed2⟩ := R0rep.pointOf_eq_iff.mp (R0rep.pointOf_objOf (R0rep.pointOf d))
        have hed : (R0rep.objOf (ε.hom.app b
              ((Limits.pullback.lift w r hr_tgt.symm) ≫ Limits.pullback.snd v tgt))) ≅ d :=
          eqToIso (congrArg R0rep.objOf
            ((congrArg (ε.hom.app b) (Limits.pullback.lift_snd w r hr_tgt.symm)).trans
              hrε)) ≪≫ ed2
        have hec : (R.objOf (π.a.app b
              ((Limits.pullback.lift w r hr_tgt.symm) ≫ Limits.pullback.fst v tgt))) ≅
            R.objOf (π.a.app b w) :=
          eqToIso (congrArg R.objOf
            (congrArg (π.a.app b) (Limits.pullback.lift_fst w r hr_tgt.symm)))
        obtain ⟨e1⟩ := hCombineIso (hsndOf (Limits.pullback.lift w r hr_tgt.symm))
          (show d.snd = (R.objOf (π.a.app b w)).fst from rfl) hed hec
        have e2 : Nonempty (CategoricalPullback.mk d.fst (R.objOf (π.a.app b w)).snd
              (d.iso ≪≫
                eqToIso (congrArg (a0.app ⟨b⟩).toFunctor.obj
                  (show d.snd = (R.objOf (π.a.app b w)).fst from rfl)) ≪≫
                (R.objOf (π.a.app b w)).iso) ≅ R.objOf x) := by
          refine ⟨CategoricalPullback.mkIso (Iso.refl _) (eqToIso hsnd_eq.symm) ?_⟩
          refine Eq.trans (b := (R.objOf x).iso.hom) ?_ ?_
          · exact (congrArg (· ≫ (R.objOf x).iso.hom)
              (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
          · show (R.objOf x).iso.hom =
              (((R.objOf x).iso ≪≫ eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj hsnd_eq) ≪≫
                  (R.objOf (π.a.app b w)).iso.symm) ≪≫
                eqToIso (congrArg (a0.app ⟨b⟩).toFunctor.obj
                  (show d.snd = (R.objOf (π.a.app b w)).fst from rfl)) ≪≫
                (R.objOf (π.a.app b w)).iso).hom ≫
                (t.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq.symm)
            simp only [Iso.trans_hom, eqToIso.hom, Iso.symm_hom, Category.assoc,
              Iso.inv_hom_id, CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_trans,
              Category.comp_id, Category.id_comp]
            simp
        obtain ⟨e2'⟩ := e2
        exact ⟨e1 ≪≫ e2'⟩
      · exact Limits.pullback.lift_fst w r hr_tgt.symm
  haveI : IsFinite tgt := htfin
  haveI : Flat tgt := htflat
  haveI : LocallyOfFinitePresentation tgt := htlfp
  haveI : Surjective tgt := hsurj_tgt
  refine ⟨hΦ.isoPullback ≪≫
    CategoryTheory.Limits.pullbackSymmetry R.toBase (yoneda.map p), ?_, inferInstance,
    inferInstance, inferInstance, inferInstance⟩
  simp [hΦ.isoPullback_hom_snd]

end HodgeAtoms.Stack
