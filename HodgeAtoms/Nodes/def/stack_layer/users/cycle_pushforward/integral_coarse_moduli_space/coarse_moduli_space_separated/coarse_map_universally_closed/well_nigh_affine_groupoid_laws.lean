module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The self fibre product of `v` carries a groupoid structure with source `s` and target `t`:
the canonical operations from the identity, inverse and composite isomorphisms in `W`,
matching the representation under `ε` ([node:space_rep_groupoid_match])
(Stacks Project, Lemma 106.13.2, Tag 0DUM, via Lemma 94.16.1, Tag 04T4). -/
@[blueprint "well_nigh_affine_groupoid_laws"]
theorem wellNighAffine_groupoid_laws (W : StackInGroupoids.{u}) (V : Scheme.{u})
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (Rrep : SpaceRep v v) (R : Scheme.{u}) (ε : yoneda.obj R ≅ Rrep.space)
    (s t : R ⟶ V)
    (hs : ε.hom ≫ Rrep.toSource = yoneda.map s)
    (ht : ε.hom ≫ Rrep.toBase = yoneda.map t) :
    ∃ G : AffineSchemeGroupoid V R,
      G.source = s ∧ G.target = t ∧ G.inverse ≫ G.inverse = 𝟙 R ∧
        SpaceRepGroupoidMatch Rrep ε G := by
  classical
  have hsub : ∀ {b : Scheme.{u}ᵒᵖ} {x y : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩}
      (f g : x ⟶ y), f = g := by
    intro b x y f g
    have h : ∀ a c : (x.down ⟶ y.down), a = c := fun a c => by cases a; cases c; rfl
    exact h f g
  have htoSource_pointOf : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor),
      Rrep.toSource.app b (Rrep.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv b c.fst := by
    intro b c
    rw [Rrep.toSource_app]
    obtain ⟨e⟩ := Rrep.pointOf_eq_iff.mp (Rrep.pointOf_objOf (Rrep.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e.hom.fst
  have htoBase_pointOf : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor),
      Rrep.toBase.app b (Rrep.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv b c.snd := by
    intro b c
    rw [Rrep.toBase_app]
    obtain ⟨e⟩ := Rrep.pointOf_eq_iff.mp (Rrep.pointOf_objOf (Rrep.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e.hom.snd
  have hsource_objOf : ∀ {b : Scheme.{u}ᵒᵖ} (x : Rrep.space.obj b),
      Pseudofunctor.ofPresheaf.objEquiv b (Rrep.objOf x).fst =
        Rrep.toSource.app b x := fun {b} x => (Rrep.toSource_app b x).symm
  have hbase_objOf : ∀ {b : Scheme.{u}ᵒᵖ} (x : Rrep.space.obj b),
      Pseudofunctor.ofPresheaf.objEquiv b (Rrep.objOf x).snd =
        Rrep.toBase.app b x := fun {b} x => (Rrep.toBase_app b x).symm
  -- The unit point attached to a map `y : b ⟶ V`.
  let unitObj : ∀ {b : Scheme.{u}ᵒᵖ} (y : b.unop ⟶ V),
      CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor :=
    fun {b} y => ⟨⟨⟨y⟩⟩, ⟨⟨y⟩⟩, Iso.refl _⟩
  let unitNat : yoneda.obj V ⟶ Rrep.space :=
    { app := fun b => TypeCat.ofHom fun y => Rrep.pointOf (unitObj y)
      naturality := fun {b b'} w => by
        ext y
        change Rrep.pointOf (unitObj (w.unop ≫ y)) =
          Rrep.space.map w (Rrep.pointOf (unitObj y))
        rw [← Rrep.pointOf_restrict]
        apply Rrep.pointOf_eq_iff.mpr
        refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
        have hs2 := twoFibreProduct_map_obj_iso_hom.{u, u + 1} v v w (unitObj y)
        change ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v v w).obj
          (unitObj y)).iso.hom = _ at hs2
        rw [hs2]
        change (v.app ⟨b'⟩).toFunctor.map (Iso.refl _).hom ≫
            (v.naturality w.toLoc).hom.toNatTrans.app ⟨⟨y⟩⟩ ≫
              (W.toSchPseudofunctor.map w.toLoc).toFunctor.map (Iso.refl _).hom ≫
                (v.naturality w.toLoc).inv.toNatTrans.app ⟨⟨y⟩⟩ =
          (Iso.refl _).hom ≫ (v.app ⟨b'⟩).toFunctor.map (Iso.refl _).hom
        simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id,
          Category.id_comp]
        exact (congrArg ((v.naturality w.toLoc).hom.toNatTrans.app ⟨⟨y⟩⟩ ≫ ·)
          (Category.id_comp _)).trans
          (Cat.Hom.hom_inv_id_toNatTrans_app (v.naturality w.toLoc) ⟨⟨y⟩⟩) }
  have hkbase : unitNat ≫ Rrep.toBase = 𝟙 _ := by
    ext b y
    change Rrep.toBase.app b (Rrep.pointOf (unitObj y)) = y
    rw [htoBase_pointOf]
    rfl
  have hksource : unitNat ≫ Rrep.toSource = 𝟙 _ := by
    ext b y
    change Rrep.toSource.app b (Rrep.pointOf (unitObj y)) = y
    rw [htoSource_pointOf]
    rfl
  let unitMap : V ⟶ R := Yoneda.fullyFaithful.preimage (unitNat ≫ ε.inv)
  have hunitMap : yoneda.map unitMap = unitNat ≫ ε.inv :=
    Yoneda.fullyFaithful.map_preimage _
  have hunit_source : unitMap ≫ s = 𝟙 V := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hunitMap]
    simp [Category.assoc, ← hs, hksource]
  have hunit_target : unitMap ≫ t = 𝟙 V := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hunitMap]
    simp [Category.assoc, ← ht, hkbase]
  -- Swapping components and inverting the isomorphism, and composing isomorphisms.
  let swapObj : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor),
      CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor :=
    fun {b} c => ⟨c.snd, c.fst, c.iso.symm⟩
  let compObj : ∀ {b : Scheme.{u}ᵒᵖ}
      (c₁ c₂ : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor),
      c₁.snd = c₂.fst →
      CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor :=
    fun {b} c₁ c₂ h => ⟨c₁.fst, c₂.snd,
      c₁.iso ≪≫ eqToIso (congrArg ((v.app ⟨b⟩).toFunctor.obj) h) ≪≫ c₂.iso⟩
  have hswapIso : ∀ {b : Scheme.{u}ᵒᵖ}
      {c d : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor}
      (e : c ≅ d), swapObj c ≅ swapObj d := by
    intro b c d e
    refine CategoricalPullback.mkIso
      ((CategoricalPullback.π₂ _ _).mapIso e) ((CategoricalPullback.π₁ _ _).mapIso e) ?_
    change (v.app ⟨b⟩).toFunctor.map e.hom.snd ≫ d.iso.inv =
      c.iso.inv ≫ (v.app ⟨b⟩).toFunctor.map e.hom.fst
    have hw := e.hom.w
    rw [← cancel_epi c.iso.hom, ← cancel_mono d.iso.hom]
    simp [Category.assoc, hw]
  have hswapRestrict : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      (c : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor),
      swapObj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v v w).obj c) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v v w).obj (swapObj c) := by
    intro b b' w c
    refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    dsimp only [swapObj, TauCeti.Stack.twoFiberProduct.map, Iso.refl_hom]
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
    simp [TauCeti.Stack.twoFiberProduct.mapIso, Category.assoc]
  -- The inverse point: swap the two components and invert the isomorphism.
  let invNat : Rrep.space ⟶ Rrep.space :=
    { app := fun b => TypeCat.ofHom fun x => Rrep.pointOf (swapObj (Rrep.objOf x))
      naturality := by
        intro b b' w
        ext x
        change Rrep.pointOf (swapObj (Rrep.objOf (Rrep.space.map w x))) =
          Rrep.space.map w (Rrep.pointOf (swapObj (Rrep.objOf x)))
        rw [← Rrep.pointOf_restrict]
        apply Rrep.pointOf_eq_iff.mpr
        obtain ⟨e0⟩ : Nonempty (Rrep.objOf (Rrep.space.map w x) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v v w).obj
              (Rrep.objOf x)) := by
          apply Rrep.pointOf_eq_iff.mp
          rw [Rrep.pointOf_objOf, Rrep.pointOf_restrict, Rrep.pointOf_objOf]
        exact ⟨hswapIso e0 ≪≫ hswapRestrict w (Rrep.objOf x)⟩ }
  let invMap : R ⟶ R := Yoneda.fullyFaithful.preimage (ε.hom ≫ invNat ≫ ε.inv)
  have hinvMap : yoneda.map invMap = ε.hom ≫ invNat ≫ ε.inv :=
    Yoneda.fullyFaithful.map_preimage _
  -- Middle components of two composable points over `b` agree.
  have hmid : ∀ {b : Scheme.{u}ᵒᵖ} (q : b.unop ⟶ pullback t s),
      (Rrep.objOf (ε.hom.app b (q ≫ pullback.fst t s))).snd =
        (Rrep.objOf (ε.hom.app b (q ≫ pullback.snd t s))).fst := by
    intro b q
    apply (Pseudofunctor.ofPresheaf.objEquiv b).injective
    rw [hbase_objOf, hsource_objOf]
    have e1 : Rrep.toBase.app b (ε.hom.app b (q ≫ pullback.fst t s)) =
        (q ≫ pullback.fst t s) ≫ t := by
      have h := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
        α.app b (q ≫ pullback.fst t s)) ht
      simpa using h
    have e2 : Rrep.toSource.app b (ε.hom.app b (q ≫ pullback.snd t s)) =
        (q ≫ pullback.snd t s) ≫ s := by
      have h := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
        α.app b (q ≫ pullback.snd t s)) hs
      simpa using h
    rw [e1, e2]
    simp [Category.assoc, pullback.condition]
  have hcompIso : ∀ {b : Scheme.{u}ᵒᵖ}
      {c₁ c₂ d₁ d₂ : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor}
      (h : c₁.snd = c₂.fst) (h' : d₁.snd = d₂.fst) (e₁ : c₁ ≅ d₁) (e₂ : c₂ ≅ d₂),
      compObj c₁ c₂ h ≅ compObj d₁ d₂ h' := by
    intro b c₁ c₂ d₁ d₂ h h' e₁ e₂
    have hmapEq : ∀ {X Y : (schemeStack V).toSchPseudofunctor.obj ⟨b⟩} (p : X = Y),
        (v.app ⟨b⟩).toFunctor.map (eqToHom p) =
          eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) p) := by
      intro X Y p
      cases p
      simp
    have hsnd : e₁.hom.snd = eqToHom ((Pseudofunctor.ofPresheaf.objEquiv b).injective
        (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e₁.hom.snd)) :=
      hsub _ _
    have hfste : e₂.hom.fst = eqToHom ((Pseudofunctor.ofPresheaf.objEquiv b).injective
        (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e₂.hom.fst)) :=
      hsub _ _
    have h1 : (v.app ⟨b⟩).toFunctor.map e₁.hom.snd =
        eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj)
          ((Pseudofunctor.ofPresheaf.objEquiv b).injective
            (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e₁.hom.snd))) :=
      (congrArg (v.app ⟨b⟩).toFunctor.map hsnd).trans (hmapEq _)
    have h2 : (v.app ⟨b⟩).toFunctor.map e₂.hom.fst =
        eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj)
          ((Pseudofunctor.ofPresheaf.objEquiv b).injective
            (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e₂.hom.fst))) :=
      (congrArg (v.app ⟨b⟩).toFunctor.map hfste).trans (hmapEq _)
    have hmidEq : (v.app ⟨b⟩).toFunctor.map e₁.hom.snd ≫
          eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h') =
        eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h) ≫
          (v.app ⟨b⟩).toFunctor.map e₂.hom.fst :=
      calc (v.app ⟨b⟩).toFunctor.map e₁.hom.snd ≫
            eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h')
          = eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj)
              ((Pseudofunctor.ofPresheaf.objEquiv b).injective
                (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e₁.hom.snd))) ≫
              eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h') :=
            congrArg (· ≫ _) h1
        _ = eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) (h.trans
              ((Pseudofunctor.ofPresheaf.objEquiv b).injective
                (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e₂.hom.fst)))) :=
            (eqToHom_trans _ _).trans rfl
        _ = eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h) ≫
              eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj)
                ((Pseudofunctor.ofPresheaf.objEquiv b).injective
                  (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj V) e₂.hom.fst))) :=
            (eqToHom_trans _ _).symm
        _ = eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h) ≫
              (v.app ⟨b⟩).toFunctor.map e₂.hom.fst :=
            congrArg (eqToHom _ ≫ ·) h2.symm
    refine CategoricalPullback.mkIso
      ((CategoricalPullback.π₁ _ _).mapIso e₁) ((CategoricalPullback.π₂ _ _).mapIso e₂) ?_
    change (v.app ⟨b⟩).toFunctor.map e₁.hom.fst ≫
        (d₁.iso.hom ≫ eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h') ≫ d₂.iso.hom) =
      (c₁.iso.hom ≫ eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h) ≫ c₂.iso.hom) ≫
        (v.app ⟨b⟩).toFunctor.map e₂.hom.snd
    have hw1 := e₁.hom.w
    have hw2 := e₂.hom.w
    calc (v.app ⟨b⟩).toFunctor.map e₁.hom.fst ≫
          (d₁.iso.hom ≫ eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h') ≫ d₂.iso.hom)
        = ((v.app ⟨b⟩).toFunctor.map e₁.hom.fst ≫ d₁.iso.hom) ≫
            (eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h') ≫ d₂.iso.hom) := by
          simp only [Category.assoc]
      _ = (c₁.iso.hom ≫ (v.app ⟨b⟩).toFunctor.map e₁.hom.snd) ≫
            (eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h') ≫ d₂.iso.hom) := by
          rw [hw1]
      _ = c₁.iso.hom ≫ (((v.app ⟨b⟩).toFunctor.map e₁.hom.snd ≫
            eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h')) ≫ d₂.iso.hom) := by
          simp only [Category.assoc]
      _ = c₁.iso.hom ≫ ((eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h) ≫
            (v.app ⟨b⟩).toFunctor.map e₂.hom.fst) ≫ d₂.iso.hom) := by
          rw [hmidEq]
      _ = c₁.iso.hom ≫ (eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h) ≫
            ((v.app ⟨b⟩).toFunctor.map e₂.hom.fst ≫ d₂.iso.hom)) := by
          simp only [Category.assoc]
      _ = c₁.iso.hom ≫ (eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h) ≫
            (c₂.iso.hom ≫ (v.app ⟨b⟩).toFunctor.map e₂.hom.snd)) := by
          rw [hw2]
      _ = (c₁.iso.hom ≫ eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h) ≫ c₂.iso.hom) ≫
            (v.app ⟨b⟩).toFunctor.map e₂.hom.snd := by
          simp only [Category.assoc]
  have hcompRestrict : ∀ {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
      {c₁ c₂ : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor}
      (h : c₁.snd = c₂.fst),
      compObj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v v w).obj c₁)
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v v w).obj c₂)
          (congrArg (fun X => ((schemeStack V).toSchPseudofunctor.map
            w.toLoc).toFunctor.obj X) h) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v v w).obj (compObj c₁ c₂ h) := by
    intro b b' w c₁ c₂ h
    obtain ⟨a₁, m₁, φ₁⟩ := c₁
    obtain ⟨m₂, a₂, φ₂⟩ := c₂
    have hmiddle : (v.naturality w.toLoc).inv.toNatTrans.app m₁ ≫
          eqToHom (congrArg ((v.app ⟨b'⟩).toFunctor.obj)
            (congrArg (fun X => ((schemeStack V).toSchPseudofunctor.map
              w.toLoc).toFunctor.obj X) h)) ≫
            (v.naturality w.toLoc).hom.toNatTrans.app m₂ =
        (W.toSchPseudofunctor.map w.toLoc).toFunctor.map
          (eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h)) := by
      cases h
      simp [Cat.Hom.inv_hom_id_toNatTrans_app]
    refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    dsimp only [compObj, TauCeti.Stack.twoFiberProduct.map, Iso.refl_hom]
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
    simp [TauCeti.Stack.twoFiberProduct.mapIso, Category.assoc,
      Cat.Hom.inv_hom_id_toNatTrans_app]
    calc (v.naturality w.toLoc).hom.toNatTrans.app a₁ ≫
          (W.toSchPseudofunctor.map w.toLoc).toFunctor.map φ₁.hom ≫
            (W.toSchPseudofunctor.map w.toLoc).toFunctor.map
              (eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h)) ≫
              (W.toSchPseudofunctor.map w.toLoc).toFunctor.map φ₂.hom ≫
                (v.naturality w.toLoc).inv.toNatTrans.app a₂
        = (v.naturality w.toLoc).hom.toNatTrans.app a₁ ≫
            (W.toSchPseudofunctor.map w.toLoc).toFunctor.map φ₁.hom ≫
              ((v.naturality w.toLoc).inv.toNatTrans.app m₁ ≫
                eqToHom (congrArg ((v.app ⟨b'⟩).toFunctor.obj)
                  (congrArg (fun X => ((schemeStack V).toSchPseudofunctor.map
                    w.toLoc).toFunctor.obj X) h)) ≫
                  (v.naturality w.toLoc).hom.toNatTrans.app m₂) ≫
                (W.toSchPseudofunctor.map w.toLoc).toFunctor.map φ₂.hom ≫
                  (v.naturality w.toLoc).inv.toNatTrans.app a₂ := by
          rw [hmiddle]
      _ = (v.naturality w.toLoc).hom.toNatTrans.app a₁ ≫
            (W.toSchPseudofunctor.map w.toLoc).toFunctor.map φ₁.hom ≫
              (v.naturality w.toLoc).inv.toNatTrans.app m₁ ≫
                eqToHom (congrArg ((v.app ⟨b'⟩).toFunctor.obj)
                  (congrArg (fun X => ((schemeStack V).toSchPseudofunctor.map
                    w.toLoc).toFunctor.obj X) h)) ≫
                  (v.naturality w.toLoc).hom.toNatTrans.app m₂ ≫
                    (W.toSchPseudofunctor.map w.toLoc).toFunctor.map φ₂.hom ≫
                      (v.naturality w.toLoc).inv.toNatTrans.app a₂ := by
          simp only [Category.assoc]
  let compNat : yoneda.obj (pullback t s) ⟶ Rrep.space :=
    { app := fun b => TypeCat.ofHom fun q => Rrep.pointOf (compObj
        (Rrep.objOf (ε.hom.app b (q ≫ pullback.fst t s)))
        (Rrep.objOf (ε.hom.app b (q ≫ pullback.snd t s))) (hmid q))
      naturality := by
        intro b b' w
        ext q
        have e1 : Nonempty (Rrep.objOf (ε.hom.app b'
            ((w.unop ≫ q : b'.unop ⟶ pullback t s) ≫ pullback.fst t s)) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v v w).obj
              (Rrep.objOf (ε.hom.app b (q ≫ pullback.fst t s)))) := by
          apply Rrep.pointOf_eq_iff.mp
          rw [Rrep.pointOf_objOf, Rrep.pointOf_restrict, Rrep.pointOf_objOf, Category.assoc]
          exact NatTrans.naturality_apply ε.hom w
            (q ≫ pullback.fst t s : b.unop ⟶ R)
        have e2 : Nonempty (Rrep.objOf (ε.hom.app b'
            ((w.unop ≫ q : b'.unop ⟶ pullback t s) ≫ pullback.snd t s)) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v v w).obj
              (Rrep.objOf (ε.hom.app b (q ≫ pullback.snd t s)))) := by
          apply Rrep.pointOf_eq_iff.mp
          rw [Rrep.pointOf_objOf, Rrep.pointOf_restrict, Rrep.pointOf_objOf, Category.assoc]
          exact NatTrans.naturality_apply ε.hom w
            (q ≫ pullback.snd t s : b.unop ⟶ R)
        obtain ⟨e1⟩ := e1
        obtain ⟨e2⟩ := e2
        change Rrep.pointOf (compObj
            (Rrep.objOf (ε.hom.app b'
              ((w.unop ≫ q : b'.unop ⟶ pullback t s) ≫ pullback.fst t s)))
            (Rrep.objOf (ε.hom.app b'
              ((w.unop ≫ q : b'.unop ⟶ pullback t s) ≫ pullback.snd t s)))
            (hmid (w.unop ≫ q))) =
          Rrep.space.map w (Rrep.pointOf (compObj
            (Rrep.objOf (ε.hom.app b (q ≫ pullback.fst t s)))
            (Rrep.objOf (ε.hom.app b (q ≫ pullback.snd t s))) (hmid q)))
        rw [← Rrep.pointOf_restrict]
        apply Rrep.pointOf_eq_iff.mpr
        exact ⟨(hcompIso (hmid (w.unop ≫ q)) (congrArg (fun X =>
            ((schemeStack V).toSchPseudofunctor.map w.toLoc).toFunctor.obj X)
            (hmid q)) e1 e2) ≪≫ hcompRestrict w (hmid q)⟩ }
  let compMap : pullback t s ⟶ R := Yoneda.fullyFaithful.preimage (compNat ≫ ε.inv)
  have hcompMap : yoneda.map compMap = compNat ≫ ε.inv :=
    Yoneda.fullyFaithful.map_preimage _
  have hobjOfPointOf : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor),
      Nonempty (Rrep.objOf (Rrep.pointOf c) ≅ c) :=
    fun {b} c => Rrep.pointOf_eq_iff.mp (Rrep.pointOf_objOf (Rrep.pointOf c))
  have hisoObjOfPoint : ∀ {b : Scheme.{u}ᵒᵖ} {x : Rrep.space.obj b}
      {c : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor}
      (hx : x = Rrep.pointOf c), Rrep.objOf x ≅ c := by
    intro b x c hx
    exact eqToIso (congrArg (fun y => Rrep.objOf y) hx) ≪≫ (hobjOfPointOf c).some
  have hswapSwap : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor),
      swapObj (swapObj c) ≅ c := by
    intro b c
    refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    dsimp only [swapObj, Iso.refl_hom]
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
    simp
  have hunitPoint : ∀ {T : Scheme.{u}} (m : T ⟶ V),
      ε.hom.app (Opposite.op T) (m ≫ unitMap) = Rrep.pointOf (unitObj m) := by
    intro T m
    have hEq : yoneda.map unitMap ≫ ε.hom = unitNat := by
      rw [hunitMap]; simp [Category.assoc]
    have h := congrArg (fun α : yoneda.obj V ⟶ Rrep.space =>
      α.app (Opposite.op T) m) hEq
    exact h
  have hinvPoint : ∀ {T : Scheme.{u}} (g : T ⟶ R),
      ε.hom.app (Opposite.op T) (g ≫ invMap) =
        Rrep.pointOf (swapObj (Rrep.objOf (ε.hom.app (Opposite.op T) g))) := by
    intro T g
    have hEq : yoneda.map invMap ≫ ε.hom = ε.hom ≫ invNat := by
      rw [hinvMap]; simp [Category.assoc]
    have h := congrArg (fun α : yoneda.obj R ⟶ Rrep.space =>
      α.app (Opposite.op T) g) hEq
    exact h
  have hcompPoint : ∀ {T : Scheme.{u}} (p : T ⟶ pullback t s),
      ε.hom.app (Opposite.op T) (p ≫ compMap) =
        Rrep.pointOf (compObj (Rrep.objOf (ε.hom.app (Opposite.op T)
            (p ≫ pullback.fst t s)))
          (Rrep.objOf (ε.hom.app (Opposite.op T) (p ≫ pullback.snd t s)))
          (hmid p)) := by
    intro T p
    have hEq : yoneda.map compMap ≫ ε.hom = compNat := by
      rw [hcompMap]; simp [Category.assoc]
    have h := congrArg (fun α : yoneda.obj (pullback t s) ⟶ Rrep.space =>
      α.app (Opposite.op T) p) hEq
    exact h
  have hinj : ∀ {T : Scheme.{u}} {g h : T ⟶ R},
      ε.hom.app (Opposite.op T) g = ε.hom.app (Opposite.op T) h → g = h := by
    intro T g h hg
    have h2 := congrArg (fun z => ε.inv.app (Opposite.op T) z) hg
    simpa using h2
  have hinv_sourceNat : invNat ≫ Rrep.toSource = Rrep.toBase := by
    ext b x
    change Rrep.toSource.app b (Rrep.pointOf (swapObj (Rrep.objOf x))) =
      Rrep.toBase.app b x
    rw [htoSource_pointOf]
    show Pseudofunctor.ofPresheaf.objEquiv b (Rrep.objOf x).snd =
      Rrep.toBase.app b x
    exact hbase_objOf x
  have hinv_targetNat : invNat ≫ Rrep.toBase = Rrep.toSource := by
    ext b x
    change Rrep.toBase.app b (Rrep.pointOf (swapObj (Rrep.objOf x))) =
      Rrep.toSource.app b x
    rw [htoBase_pointOf]
    show Pseudofunctor.ofPresheaf.objEquiv b (Rrep.objOf x).fst =
      Rrep.toSource.app b x
    exact hsource_objOf x
  have hinv_source : invMap ≫ s = t := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hinvMap]
    simp [Category.assoc, ← hs, ← ht, hinv_sourceNat]
  have hinv_target : invMap ≫ t = s := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hinvMap]
    simp [Category.assoc, ← ht, ← hs, hinv_targetNat]
  have hcomp_sourceNat : compNat ≫ Rrep.toSource =
      yoneda.map (pullback.fst t s ≫ s) := by
    ext b q
    change Rrep.toSource.app b (Rrep.pointOf (compObj
        (Rrep.objOf (ε.hom.app b (q ≫ pullback.fst t s : b.unop ⟶ R)))
        (Rrep.objOf (ε.hom.app b (q ≫ pullback.snd t s : b.unop ⟶ R)))
        (hmid (q : b.unop ⟶ pullback t s)))) =
      (q ≫ pullback.fst t s ≫ s : b.unop ⟶ V)
    rw [htoSource_pointOf]
    show Pseudofunctor.ofPresheaf.objEquiv b
        (Rrep.objOf (ε.hom.app b (q ≫ pullback.fst t s : b.unop ⟶ R))).fst =
      (q ≫ pullback.fst t s ≫ s : b.unop ⟶ V)
    rw [hsource_objOf]
    have h := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
      α.app b (q ≫ pullback.fst t s : b.unop ⟶ R)) hs
    simpa [Category.assoc] using h
  have hcomp_targetNat : compNat ≫ Rrep.toBase =
      yoneda.map (pullback.snd t s ≫ t) := by
    ext b q
    change Rrep.toBase.app b (Rrep.pointOf (compObj
        (Rrep.objOf (ε.hom.app b (q ≫ pullback.fst t s : b.unop ⟶ R)))
        (Rrep.objOf (ε.hom.app b (q ≫ pullback.snd t s : b.unop ⟶ R)))
        (hmid (q : b.unop ⟶ pullback t s)))) =
      (q ≫ pullback.snd t s ≫ t : b.unop ⟶ V)
    rw [htoBase_pointOf]
    show Pseudofunctor.ofPresheaf.objEquiv b
        (Rrep.objOf (ε.hom.app b (q ≫ pullback.snd t s : b.unop ⟶ R))).snd =
      (q ≫ pullback.snd t s ≫ t : b.unop ⟶ V)
    rw [hbase_objOf]
    have h := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
      α.app b (q ≫ pullback.snd t s : b.unop ⟶ R)) ht
    simpa [Category.assoc] using h
  have hcomp_source : compMap ≫ s = pullback.fst t s ≫ s := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hcompMap]
    simp [Category.assoc, ← hs, hcomp_sourceNat]
  have hcomp_target : compMap ≫ t = pullback.snd t s ≫ t := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hcompMap]
    simp [Category.assoc, ← ht, hcomp_targetNat]
  have hinv_involutiveNat : invNat ≫ invNat = 𝟙 Rrep.space := by
    ext b x
    change Rrep.pointOf (swapObj (Rrep.objOf
        (Rrep.pointOf (swapObj (Rrep.objOf x))))) = x
    conv_rhs => rw [← Rrep.pointOf_objOf x]
    apply Rrep.pointOf_eq_iff.mpr
    obtain ⟨e⟩ := hobjOfPointOf (swapObj (Rrep.objOf x))
    exact ⟨hswapIso e ≪≫ hswapSwap (Rrep.objOf x)⟩
  have hinv_inv : invMap ≫ invMap = 𝟙 R := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hinvMap]
    simp [Category.assoc, hinv_involutiveNat]
    rw [← Category.assoc invNat invNat ε.inv, hinv_involutiveNat]
    simp
  have hcompUnitLeft : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor),
      compObj (unitObj (Pseudofunctor.ofPresheaf.objEquiv b c.fst)) c rfl ≅ c := by
    intro b c
    refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    change (v.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ c.iso.hom =
      ((Iso.refl _).hom ≫ eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) rfl) ≫
        c.iso.hom) ≫ (v.app ⟨b⟩).toFunctor.map (𝟙 _)
    simp
  have hcompUnitRight : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor),
      compObj c (unitObj (Pseudofunctor.ofPresheaf.objEquiv b c.snd)) rfl ≅ c := by
    intro b c
    have hmapid : (v.app ⟨b⟩).toFunctor.map
        (𝟙 (unitObj (Pseudofunctor.ofPresheaf.objEquiv b c.snd)).snd) = 𝟙 _ :=
      CategoryTheory.Functor.map_id _ _
    refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    change (v.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ c.iso.hom =
      (c.iso.hom ≫ eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) rfl) ≫
        (unitObj (Pseudofunctor.ofPresheaf.objEquiv b c.snd)).iso.hom) ≫
        (v.app ⟨b⟩).toFunctor.map
          (𝟙 (unitObj (Pseudofunctor.ofPresheaf.objEquiv b c.snd)).snd)
    rw [hmapid]
    simp [unitObj]
    exact (Category.comp_id _).symm.trans
      (congrArg (c.iso.hom ≫ ·) (Category.comp_id _).symm)
  have hcompInvLeft : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor),
      compObj c (swapObj c) rfl ≅
        unitObj (Pseudofunctor.ofPresheaf.objEquiv b c.fst) := by
    intro b c
    refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    change (v.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ (Iso.refl _).hom =
      (c.iso.hom ≫ eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) rfl) ≫
        c.iso.inv) ≫ (v.app ⟨b⟩).toFunctor.map (𝟙 _)
    simp
  have hcompInvRight : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor),
      compObj (swapObj c) c rfl ≅
        unitObj (Pseudofunctor.ofPresheaf.objEquiv b c.snd) := by
    intro b c
    refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    change (v.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ (Iso.refl _).hom =
      (c.iso.inv ≫ eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) rfl) ≫
        c.iso.hom) ≫ (v.app ⟨b⟩).toFunctor.map (𝟙 _)
    simp
  have hcompAssoc : ∀ {b : Scheme.{u}ᵒᵖ}
      {c₁ c₂ c₃ : CategoricalPullback (v.app ⟨b⟩).toFunctor (v.app ⟨b⟩).toFunctor}
      (h₁₂ : c₁.snd = c₂.fst) (h₂₃ : c₂.snd = c₃.fst),
      compObj (compObj c₁ c₂ h₁₂) c₃ h₂₃ ≅ compObj c₁ (compObj c₂ c₃ h₂₃) h₁₂ := by
    intro b c₁ c₂ c₃ h₁₂ h₂₃
    refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
    change (v.app ⟨b⟩).toFunctor.map (𝟙 _) ≫
        (c₁.iso.hom ≫ eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h₁₂) ≫
          (c₂.iso.hom ≫ eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h₂₃) ≫
            c₃.iso.hom)) =
      ((c₁.iso.hom ≫ eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h₁₂) ≫
          c₂.iso.hom) ≫ eqToHom (congrArg ((v.app ⟨b⟩).toFunctor.obj) h₂₃) ≫
            c₃.iso.hom) ≫ (v.app ⟨b⟩).toFunctor.map (𝟙 _)
    simp only [Category.assoc, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]
  have hmidOf : ∀ {T : Scheme.{u}} {f g : T ⟶ R} (hfg : f ≫ t = g ≫ s),
      (Rrep.objOf (ε.hom.app (Opposite.op T) f)).snd =
        (Rrep.objOf (ε.hom.app (Opposite.op T) g)).fst := by
    intro T f g hfg
    apply (Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T)).injective
    rw [hbase_objOf, hsource_objOf]
    have e1 : Rrep.toBase.app (Opposite.op T) (ε.hom.app (Opposite.op T) f) =
        f ≫ t := by
      have h := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
        α.app (Opposite.op T) f) ht
      simpa using h
    have e2 : Rrep.toSource.app (Opposite.op T) (ε.hom.app (Opposite.op T) g) =
        g ≫ s := by
      have h := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
        α.app (Opposite.op T) g) hs
      simpa using h
    rw [e1, e2, hfg]
  have hmidPt : ∀ {T : Scheme.{u}} {x y : Rrep.space.obj (Opposite.op T)},
      Rrep.toBase.app (Opposite.op T) x = Rrep.toSource.app (Opposite.op T) y →
      (Rrep.objOf x).snd = (Rrep.objOf y).fst := by
    intro T x y hxy
    apply (Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T)).injective
    rw [hbase_objOf, hsource_objOf]
    exact hxy
  have hmatchComp : ∀ {T : Scheme.{u}} (p q : T ⟶ R) (h : p ≫ t = q ≫ s)
      (hmid : (Rrep.objOf (ε.hom.app (Opposite.op T) p)).snd =
        (Rrep.objOf (ε.hom.app (Opposite.op T) q)).fst),
      ε.hom.app (Opposite.op T) (pullback.lift p q h ≫ compMap) =
        Rrep.pointOf ⟨(Rrep.objOf (ε.hom.app (Opposite.op T) p)).fst,
          (Rrep.objOf (ε.hom.app (Opposite.op T) q)).snd,
          (Rrep.objOf (ε.hom.app (Opposite.op T) p)).iso ≪≫
            eqToIso (congrArg (v.app ⟨Opposite.op T⟩).toFunctor.obj hmid) ≪≫
            (Rrep.objOf (ε.hom.app (Opposite.op T) q)).iso⟩ := by
    intro T p q h hmid
    have hh := hcompPoint (pullback.lift p q h)
    simp only [pullback.lift_fst, pullback.lift_snd] at hh
    exact hh
  refine ⟨{ source := s
            target := t
            unit := unitMap
            inverse := invMap
            composition := compMap
            unit_source := hunit_source
            unit_target := hunit_target
            inverse_source := hinv_source
            inverse_target := hinv_target
            composition_source := hcomp_source
            composition_target := hcomp_target
            left_unit := by
              intro T f
              apply hinj
              rw [hcompPoint]
              have hpt1 : ε.hom.app (Opposite.op T)
                  ((pullback.lift (f ≫ s ≫ unitMap) f
                    (by simp [Category.assoc, hunit_target])) ≫ pullback.fst t s) =
                  Rrep.pointOf (unitObj (f ≫ s)) := by
                rw [pullback.lift_fst, ← Category.assoc, hunitPoint]
              have hpt2 : ε.hom.app (Opposite.op T)
                  ((pullback.lift (f ≫ s ≫ unitMap) f
                    (by simp [Category.assoc, hunit_target])) ≫ pullback.snd t s) =
                  ε.hom.app (Opposite.op T) f := by
                rw [pullback.lift_snd]
              have hα : Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T)
                  (Rrep.objOf (ε.hom.app (Opposite.op T) f)).fst = f ≫ s := by
                rw [hsource_objOf]
                have h := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
                  α.app (Opposite.op T) f) hs
                simpa using h
              conv_rhs => rw [← Rrep.pointOf_objOf (ε.hom.app (Opposite.op T) f)]
              apply Rrep.pointOf_eq_iff.mpr
              exact ⟨(hcompIso (hmid (pullback.lift (f ≫ s ≫ unitMap) f
                    (by simp [Category.assoc, hunit_target]))) rfl
                  (hisoObjOfPoint hpt1 ≪≫
                    eqToIso (congrArg (fun y => unitObj y) hα.symm))
                  (eqToIso (congrArg (fun y => Rrep.objOf y) hpt2))) ≪≫
                hcompUnitLeft (Rrep.objOf (ε.hom.app (Opposite.op T) f))⟩
            right_unit := by
              intro T f
              apply hinj
              rw [hcompPoint]
              have hpt1 : ε.hom.app (Opposite.op T)
                  ((pullback.lift f (f ≫ t ≫ unitMap)
                    (by simp [Category.assoc, hunit_source])) ≫ pullback.fst t s) =
                  ε.hom.app (Opposite.op T) f := by
                rw [pullback.lift_fst]
              have hpt2 : ε.hom.app (Opposite.op T)
                  ((pullback.lift f (f ≫ t ≫ unitMap)
                    (by simp [Category.assoc, hunit_source])) ≫ pullback.snd t s) =
                  Rrep.pointOf (unitObj (f ≫ t)) := by
                rw [pullback.lift_snd, ← Category.assoc, hunitPoint]
              have hβ : Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T)
                  (Rrep.objOf (ε.hom.app (Opposite.op T) f)).snd = f ≫ t := by
                rw [hbase_objOf]
                have h := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
                  α.app (Opposite.op T) f) ht
                simpa using h
              conv_rhs => rw [← Rrep.pointOf_objOf (ε.hom.app (Opposite.op T) f)]
              apply Rrep.pointOf_eq_iff.mpr
              exact ⟨(hcompIso (hmid (pullback.lift f (f ≫ t ≫ unitMap)
                    (by simp [Category.assoc, hunit_source]))) rfl
                  (eqToIso (congrArg (fun y => Rrep.objOf y) hpt1))
                  (hisoObjOfPoint hpt2 ≪≫
                    eqToIso (congrArg (fun y => unitObj y) hβ.symm))) ≪≫
                hcompUnitRight (Rrep.objOf (ε.hom.app (Opposite.op T) f))⟩
            left_inverse := by
              intro T f
              apply hinj
              rw [hcompPoint]
              have hpt1 : ε.hom.app (Opposite.op T)
                  ((pullback.lift f (f ≫ invMap)
                    (by simp [Category.assoc, hinv_source])) ≫ pullback.fst t s) =
                  ε.hom.app (Opposite.op T) f := by
                rw [pullback.lift_fst]
              have hpt2 : ε.hom.app (Opposite.op T)
                  ((pullback.lift f (f ≫ invMap)
                    (by simp [Category.assoc, hinv_source])) ≫ pullback.snd t s) =
                  Rrep.pointOf (swapObj (Rrep.objOf (ε.hom.app (Opposite.op T) f))) := by
                rw [pullback.lift_snd]
                exact hinvPoint f
              have hα : Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T)
                  (Rrep.objOf (ε.hom.app (Opposite.op T) f)).fst = f ≫ s := by
                rw [hsource_objOf]
                have h := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
                  α.app (Opposite.op T) f) hs
                simpa using h
              rw [← Category.assoc f s unitMap, hunitPoint]
              apply Rrep.pointOf_eq_iff.mpr
              exact ⟨(hcompIso (hmid (pullback.lift f (f ≫ invMap)
                    (by simp [Category.assoc, hinv_source]))) rfl
                  (eqToIso (congrArg (fun y => Rrep.objOf y) hpt1))
                  (hisoObjOfPoint hpt2)) ≪≫
                hcompInvLeft (Rrep.objOf (ε.hom.app (Opposite.op T) f)) ≪≫
                  eqToIso (congrArg (fun y => unitObj y) hα)⟩
            right_inverse := by
              intro T f
              apply hinj
              rw [hcompPoint]
              have hpt1 : ε.hom.app (Opposite.op T)
                  ((pullback.lift (f ≫ invMap) f
                    (by simp [Category.assoc, hinv_target])) ≫ pullback.fst t s) =
                  Rrep.pointOf (swapObj (Rrep.objOf (ε.hom.app (Opposite.op T) f))) := by
                rw [pullback.lift_fst]
                exact hinvPoint f
              have hpt2 : ε.hom.app (Opposite.op T)
                  ((pullback.lift (f ≫ invMap) f
                    (by simp [Category.assoc, hinv_target])) ≫ pullback.snd t s) =
                  ε.hom.app (Opposite.op T) f := by
                rw [pullback.lift_snd]
              have hβ : Pseudofunctor.ofPresheaf.objEquiv (Opposite.op T)
                  (Rrep.objOf (ε.hom.app (Opposite.op T) f)).snd = f ≫ t := by
                rw [hbase_objOf]
                have h := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
                  α.app (Opposite.op T) f) ht
                simpa using h
              rw [← Category.assoc f t unitMap, hunitPoint]
              apply Rrep.pointOf_eq_iff.mpr
              exact ⟨(hcompIso (hmid (pullback.lift (f ≫ invMap) f
                    (by simp [Category.assoc, hinv_target]))) rfl
                  (hisoObjOfPoint hpt1)
                  (eqToIso (congrArg (fun y => Rrep.objOf y) hpt2))) ≪≫
                hcompInvRight (Rrep.objOf (ε.hom.app (Opposite.op T) f)) ≪≫
                  eqToIso (congrArg (fun y => unitObj y) hβ)⟩
            associativity := by
              intro T f g h hfg hgh
              apply hinj
              rw [hcompPoint, hcompPoint]
              have hpt12 : ε.hom.app (Opposite.op T)
                  ((pullback.lift f g hfg) ≫ compMap) =
                  Rrep.pointOf (compObj (Rrep.objOf (ε.hom.app (Opposite.op T) f))
                    (Rrep.objOf (ε.hom.app (Opposite.op T) g)) (hmidOf hfg)) := by
                rw [hcompPoint]
                simp only [pullback.lift_fst, pullback.lift_snd]
              have hpt23 : ε.hom.app (Opposite.op T)
                  ((pullback.lift g h hgh) ≫ compMap) =
                  Rrep.pointOf (compObj (Rrep.objOf (ε.hom.app (Opposite.op T) g))
                    (Rrep.objOf (ε.hom.app (Opposite.op T) h)) (hmidOf hgh)) := by
                rw [hcompPoint]
                simp only [pullback.lift_fst, pullback.lift_snd]
              have hptLsnd : ε.hom.app (Opposite.op T)
                  ((pullback.lift ((pullback.lift f g hfg) ≫ compMap) h
                    (by simpa [Category.assoc, hcomp_target] using hgh)) ≫
                      pullback.snd t s) =
                  ε.hom.app (Opposite.op T) h := by
                rw [pullback.lift_snd]
              have hptLf : ε.hom.app (Opposite.op T)
                  ((pullback.lift ((pullback.lift f g hfg) ≫ compMap) h
                    (by simpa [Category.assoc, hcomp_target] using hgh)) ≫
                      pullback.fst t s) =
                  ε.hom.app (Opposite.op T) ((pullback.lift f g hfg) ≫ compMap) := by
                rw [pullback.lift_fst]
              have hptRfst : ε.hom.app (Opposite.op T)
                  ((pullback.lift f ((pullback.lift g h hgh) ≫ compMap)
                    (by simpa [Category.assoc, hcomp_source] using hfg)) ≫
                      pullback.fst t s) =
                  ε.hom.app (Opposite.op T) f := by
                rw [pullback.lift_fst]
              have hptRsnd : ε.hom.app (Opposite.op T)
                  ((pullback.lift f ((pullback.lift g h hgh) ≫ compMap)
                    (by simpa [Category.assoc, hcomp_source] using hfg)) ≫
                      pullback.snd t s) =
                  ε.hom.app (Opposite.op T) ((pullback.lift g h hgh) ≫ compMap) := by
                rw [pullback.lift_snd]
              have hmidL : (Rrep.objOf (ε.hom.app (Opposite.op T)
                    ((pullback.lift f g hfg) ≫ compMap))).snd =
                  (Rrep.objOf (ε.hom.app (Opposite.op T)
                    ((pullback.lift ((pullback.lift f g hfg) ≫ compMap) h
                      (by simpa [Category.assoc, hcomp_target] using hgh)) ≫
                        pullback.snd t s))).fst := by
                apply hmidPt
                have e1 : Rrep.toBase.app (Opposite.op T)
                    (ε.hom.app (Opposite.op T) ((pullback.lift f g hfg) ≫ compMap)) =
                    ((pullback.lift f g hfg) ≫ compMap) ≫ t := by
                  have hh := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
                    α.app (Opposite.op T) ((pullback.lift f g hfg) ≫ compMap)) ht
                  simpa using hh
                have e2 : Rrep.toSource.app (Opposite.op T)
                    (ε.hom.app (Opposite.op T)
                      ((pullback.lift ((pullback.lift f g hfg) ≫ compMap) h
                        (by simpa [Category.assoc, hcomp_target] using hgh)) ≫
                          pullback.snd t s)) =
                    ((pullback.lift ((pullback.lift f g hfg) ≫ compMap) h
                      (by simpa [Category.assoc, hcomp_target] using hgh)) ≫
                        pullback.snd t s) ≫ s := by
                  have hh := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
                    α.app (Opposite.op T)
                      ((pullback.lift ((pullback.lift f g hfg) ≫ compMap) h
                        (by simpa [Category.assoc, hcomp_target] using hgh)) ≫
                          pullback.snd t s)) hs
                  simpa using hh
                rw [e1, e2]
                simp [Category.assoc, hcomp_target, hgh]
              have hmidR : (Rrep.objOf (ε.hom.app (Opposite.op T) f)).snd =
                  (Rrep.objOf (ε.hom.app (Opposite.op T)
                    ((pullback.lift g h hgh) ≫ compMap))).fst := by
                apply hmidPt
                have e1 : Rrep.toBase.app (Opposite.op T)
                    (ε.hom.app (Opposite.op T) f) = f ≫ t := by
                  have hh := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
                    α.app (Opposite.op T) f) ht
                  simpa using hh
                have e2 : Rrep.toSource.app (Opposite.op T)
                    (ε.hom.app (Opposite.op T)
                      ((pullback.lift g h hgh) ≫ compMap)) =
                    ((pullback.lift g h hgh) ≫ compMap) ≫ s := by
                  have hh := congrArg (fun α : yoneda.obj R ⟶ yoneda.obj V =>
                    α.app (Opposite.op T) ((pullback.lift g h hgh) ≫ compMap)) hs
                  simpa using hh
                rw [e1, e2]
                simp [Category.assoc, hcomp_source, hfg]
              apply Rrep.pointOf_eq_iff.mpr
              exact ⟨(hcompIso (hmid (pullback.lift ((pullback.lift f g hfg) ≫ compMap) h
                    (by simpa [Category.assoc, hcomp_target] using hgh))) hmidL
                  (eqToIso (congrArg (fun y => Rrep.objOf y) hptLf)) (Iso.refl _)) ≪≫
                (hcompIso (c₁ := Rrep.objOf (ε.hom.app (Opposite.op T)
                    ((pullback.lift f g hfg) ≫ compMap)))
                  (c₂ := Rrep.objOf (ε.hom.app (Opposite.op T)
                    ((pullback.lift ((pullback.lift f g hfg) ≫ compMap) h
                      (by simpa [Category.assoc, hcomp_target] using hgh)) ≫
                        pullback.snd t s)))
                  (d₁ := compObj (Rrep.objOf (ε.hom.app (Opposite.op T) f))
                    (Rrep.objOf (ε.hom.app (Opposite.op T) g)) (hmidOf hfg))
                  (d₂ := Rrep.objOf (ε.hom.app (Opposite.op T) h))
                  hmidL (hmidOf hgh) (hisoObjOfPoint hpt12)
                  (eqToIso (congrArg (fun y => Rrep.objOf y) hptLsnd))) ≪≫
                (hcompAssoc (hmidOf hfg) (hmidOf hgh)) ≪≫
                (hcompIso (c₁ := Rrep.objOf (ε.hom.app (Opposite.op T) f))
                  (c₂ := compObj (Rrep.objOf (ε.hom.app (Opposite.op T) g))
                    (Rrep.objOf (ε.hom.app (Opposite.op T) h)) (hmidOf hgh))
                  (d₁ := Rrep.objOf (ε.hom.app (Opposite.op T) f))
                  (d₂ := Rrep.objOf (ε.hom.app (Opposite.op T)
                    ((pullback.lift g h hgh) ≫ compMap)))
                  (hmidOf hfg) hmidR (Iso.refl _)
                  (hisoObjOfPoint hpt23).symm) ≪≫
                (hcompIso hmidR (hmid (pullback.lift f
                    ((pullback.lift g h hgh) ≫ compMap)
                    (by simpa [Category.assoc, hcomp_source] using hfg)))
                  (eqToIso (congrArg (fun y => Rrep.objOf y) hptRfst)).symm
                  (eqToIso (congrArg (fun y => Rrep.objOf y) hptRsnd.symm)))⟩ }, rfl, rfl,
          hinv_inv, ⟨hunitPoint, hinvPoint, hmatchComp⟩⟩

end HodgeAtoms.Stack
