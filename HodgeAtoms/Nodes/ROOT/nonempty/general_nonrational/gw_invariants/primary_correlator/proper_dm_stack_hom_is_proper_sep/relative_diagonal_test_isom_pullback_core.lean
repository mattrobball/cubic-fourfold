module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import TauCeti.AlgebraicGeometry.Stack.Basic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Equalizer
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma catPullback_eq_of_iso {F : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {v w : (schemeStack T).toSchPseudofunctor ⟶ F} {W : Scheme.{u}ᵒᵖ}
    {c₁ c₂ : CategoricalPullback (v.app ⟨W⟩).toFunctor (w.app ⟨W⟩).toFunctor}
    (φ : c₁ ≅ c₂) : c₁ = c₂ := by
  have hfst : c₁.fst = c₂.fst := ULift.ext (Discrete.ext (Discrete.eq_of_hom φ.hom.fst))
  have hsnd : c₁.snd = c₂.snd := ULift.ext (Discrete.ext (Discrete.eq_of_hom φ.hom.snd))
  rcases c₁ with ⟨f₁, s₁, i₁⟩
  rcases c₂ with ⟨f₂, s₂, i₂⟩
  dsimp only at hfst hsnd
  subst hfst hsnd
  congr 1
  ext
  have hw := φ.hom.w
  have h1 : φ.hom.fst = 𝟙 f₁ := by cases φ.hom.fst; rfl
  have h2 : φ.hom.snd = 𝟙 s₁ := by cases φ.hom.snd; rfl
  rw [h1, h2, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.id_comp, Category.comp_id] at hw
  exact hw.symm

private lemma spaceRep_obj_injective {F : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {v w : (schemeStack T).toSchPseudofunctor ⟶ F} (V : SpaceRep v w) (W : Scheme.{u}ᵒᵖ)
    {x y : V.space.obj W}
    (h : (V.equiv W).obj (show ULift.{u + 1} (Discrete (V.space.obj W)) from ⟨⟨x⟩⟩) =
      (V.equiv W).obj ⟨⟨y⟩⟩) : x = y := by
  have := V.isEquivalence W
  exact Discrete.eq_of_hom ((V.equiv W).preimage (eqToHom h))

private noncomputable def spaceRep_preimage {F : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {v w : (schemeStack T).toSchPseudofunctor ⟶ F} (V : SpaceRep v w) (W : Scheme.{u}ᵒᵖ)
    (c : CategoricalPullback (v.app ⟨W⟩).toFunctor (w.app ⟨W⟩).toFunctor) : V.space.obj W :=
  V.pointOf c

private lemma spaceRep_equiv_preimage {F : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {v w : (schemeStack T).toSchPseudofunctor ⟶ F} (V : SpaceRep v w) (W : Scheme.{u}ᵒᵖ)
    (c : CategoricalPullback (v.app ⟨W⟩).toFunctor (w.app ⟨W⟩).toFunctor) :
    (V.equiv W).obj (show ULift.{u + 1} (Discrete (V.space.obj W)) from ⟨⟨spaceRep_preimage V W c⟩⟩) =
      c := by
  have := V.isEquivalence W
  exact catPullback_eq_of_iso ((V.equiv W).objObjPreimageIso c)

private lemma spaceRep_map_equiv {F : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {v w : (schemeStack T).toSchPseudofunctor ⟶ F} (V : SpaceRep v w)
    {W W' : Scheme.{u}ᵒᵖ} (u : W ⟶ W') (x : V.space.obj W) :
    (V.equiv W').obj (show ULift.{u + 1} (Discrete (V.space.obj W')) from ⟨⟨V.space.map u x⟩⟩) =
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} v w u).obj
        ((V.equiv W).obj ⟨⟨x⟩⟩) :=
  catPullback_eq_of_iso ((V.naturality u).app ⟨⟨x⟩⟩)

private lemma vcomp_naturality_inv_app {F G H : SchPseudofunctor.{u}}
    (η : F ⟶ G) (θ : G ⟶ H) {W W' : Scheme.{u}ᵒᵖ} (u : W ⟶ W') (x : F.obj ⟨W⟩) :
    ((η ≫ θ).naturality u.toLoc).inv.toNatTrans.app x =
      (θ.naturality u.toLoc).inv.toNatTrans.app ((η.app ⟨W⟩).toFunctor.obj x) ≫
        (θ.app ⟨W'⟩).toFunctor.map ((η.naturality u.toLoc).inv.toNatTrans.app x) := by
  change ((((𝟙 _ ≫ (θ.naturality u.toLoc).inv.toNatTrans.app ((η.app ⟨W⟩).toFunctor.obj x)) ≫ 𝟙 _) ≫
      (θ.app ⟨W'⟩).toFunctor.map ((η.naturality u.toLoc).inv.toNatTrans.app x)) ≫ 𝟙 _) = _
  simp only [Category.id_comp, Category.comp_id]

/-- Construct the relative diagonal test from the subspace of the relative Isom presheaf
whose isomorphisms agree with the test comparison in the target. -/
theorem relativeDiagonalTest_of_isomSubspace
    {X Y : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}}
    (p : X.StrongTrans Y)
    (δ : X ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p p)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst p p ≅ 𝟙 X)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd p p ≅ 𝟙 X)
    (hcompat : eA.hom ▷ p = (α_ δ (TauCeti.Stack.twoFiberProduct.fst p p) p).hom ≫
      δ ◁ (twoFibreProductComm p p).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd p p) p).inv ≫ eB.hom ▷ p)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p p) :
    let a := t ≫ TauCeti.Stack.twoFiberProduct.fst p p
    let b := t ≫ TauCeti.Stack.twoFiberProduct.snd p p
    ∀ (S : SpaceRep a b) (P : SchemePresheaf.{u})
      (i : P ⟶ S.isomSpace) (qT : P ⟶ yoneda.obj T),
      IsAlgebraicSpace P → i ≫ S.isomToBase = qT →
      (∀ W, Function.Injective (i.app W)) →
      (∀ (W : Scheme.{u}ᵒᵖ) (z : P.obj W),
        let source := (S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z)⟩⟩
        let g : W.unop ⟶ T := qT.app W z
        (⟨source.fst, source.snd, (p.app ⟨W⟩).toFunctor.mapIso source.iso⟩ :
          CategoricalPullback ((a ≫ p).app ⟨W⟩).toFunctor ((b ≫ p).app ⟨W⟩).toFunctor) =
          ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, ((t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩).iso⟩) →
      (∀ (W : Scheme.{u}ᵒᵖ) (g : W.unop ⟶ T)
        (τ : (a.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅ (b.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩)
        (x : S.isomSpace.obj W),
        (S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩ =
          ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, τ⟩ →
        (p.app ⟨W⟩).toFunctor.map τ.hom = ((t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩).iso.hom →
        ∃ z : P.obj W, i.app W z = x) →
      ∃ (R : SpaceRep δ t) (h : R.space = P), eqToHom h ≫ qT = R.toBase := by
  intro a b S P i qT hP_alg hi_base hi_inj hcomp hLift
  have ha_nat_hom : ∀ {W W' : Scheme.{u}ᵒᵖ} (u : W ⟶ W')
      (g : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩),
      (a.naturality u.toLoc).hom.toNatTrans.app g =
        ((t.naturality u.toLoc).hom.toNatTrans.app g).fst := fun {W W'} u g => by
    rw [CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app t (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) u.toLoc g]
    exact Category.comp_id _
  have hb_nat_inv : ∀ {W W' : Scheme.{u}ᵒᵖ} (u : W ⟶ W')
      (g : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩),
      (b.naturality u.toLoc).inv.toNatTrans.app g =
        ((t.naturality u.toLoc).inv.toNatTrans.app g).snd := fun {W W'} u g => by
    rw [vcomp_naturality_inv_app t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) u g]
    exact Category.id_comp _
  let eA_iso : ∀ W : Scheme.{u}ᵒᵖ, (δ ≫ TauCeti.Stack.twoFiberProduct.fst p p).app ⟨W⟩ ≅
      Pseudofunctor.StrongTrans.app (𝟙 X) ⟨W⟩ :=
    fun W =>
      { hom := eA.hom.as.app ⟨W⟩
        inv := eA.inv.as.app ⟨W⟩
        hom_inv_id := congrArg (fun f => f.as.app ⟨W⟩) eA.hom_inv_id
        inv_hom_id := congrArg (fun f => f.as.app ⟨W⟩) eA.inv_hom_id }
  let eB_iso : ∀ W : Scheme.{u}ᵒᵖ, (δ ≫ TauCeti.Stack.twoFiberProduct.snd p p).app ⟨W⟩ ≅
      Pseudofunctor.StrongTrans.app (𝟙 X) ⟨W⟩ :=
    fun W =>
      { hom := eB.hom.as.app ⟨W⟩
        inv := eB.inv.as.app ⟨W⟩
        hom_inv_id := congrArg (fun f => f.as.app ⟨W⟩) eB.hom_inv_id
        inv_hom_id := congrArg (fun f => f.as.app ⟨W⟩) eB.inv_hom_id }
  -- Evaluate `hcompat`, `eA.naturality`, `eB.naturality` on objects.
  have hcompat_app : ∀ (W : Scheme.{u}ᵒᵖ) (x : X.obj ⟨W⟩),
      (p.app ⟨W⟩).toFunctor.map ((eA.hom.as.app ⟨W⟩).toNatTrans.app x) =
        ((δ.app ⟨W⟩).toFunctor.obj x).iso.hom ≫
          (p.app ⟨W⟩).toFunctor.map ((eB.hom.as.app ⟨W⟩).toNatTrans.app x) := fun W x => by
    have h := congrArg (fun (η : (δ ≫ TauCeti.Stack.twoFiberProduct.fst p p) ≫ p ⟶ 𝟙 X ≫ p) =>
      (η.as.app ⟨W⟩).toNatTrans.app x) hcompat
    change (p.app ⟨W⟩).toFunctor.map ((eA.hom.as.app ⟨W⟩).toNatTrans.app x) =
      𝟙 _ ≫ ((δ.app ⟨W⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫
        (p.app ⟨W⟩).toFunctor.map ((eB.hom.as.app ⟨W⟩).toNatTrans.app x) at h
    simpa only [Category.id_comp] using h
  have heA_nat : ∀ {W W' : Scheme.{u}ᵒᵖ} (u : W ⟶ W') (x : X.obj ⟨W⟩),
      (eA.hom.as.app ⟨W'⟩).toNatTrans.app ((X.map u.toLoc).toFunctor.obj x) =
        ((δ.naturality u.toLoc).hom.toNatTrans.app x).fst ≫
          (X.map u.toLoc).toFunctor.map ((eA.hom.as.app ⟨W⟩).toNatTrans.app x) := fun {W W'} u x => by
    have h := congrArg (fun η => η.toNatTrans.app x) (eA.hom.as.naturality u.toLoc)
    change (eA.hom.as.app ⟨W'⟩).toNatTrans.app ((X.map u.toLoc).toFunctor.obj x) ≫
        (𝟙 _ ≫ 𝟙 _) =
      (𝟙 _ ≫ ((δ.naturality u.toLoc).hom.toNatTrans.app x).fst ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (X.map u.toLoc).toFunctor.map ((eA.hom.as.app ⟨W⟩).toNatTrans.app x) at h
    simpa only [Category.id_comp, Category.comp_id] using h
  have heB_nat : ∀ {W W' : Scheme.{u}ᵒᵖ} (u : W ⟶ W') (x : X.obj ⟨W⟩),
      (eB.hom.as.app ⟨W'⟩).toNatTrans.app ((X.map u.toLoc).toFunctor.obj x) =
        ((δ.naturality u.toLoc).hom.toNatTrans.app x).snd ≫
          (X.map u.toLoc).toFunctor.map ((eB.hom.as.app ⟨W⟩).toNatTrans.app x) := fun {W W'} u x => by
    have h := congrArg (fun η => η.toNatTrans.app x) (eB.hom.as.naturality u.toLoc)
    change (eB.hom.as.app ⟨W'⟩).toNatTrans.app ((X.map u.toLoc).toFunctor.obj x) ≫
        (𝟙 _ ≫ 𝟙 _) =
      (𝟙 _ ≫ ((δ.naturality u.toLoc).hom.toNatTrans.app x).snd ≫ 𝟙 _ ≫ 𝟙 _ ≫ 𝟙 _) ≫
        (X.map u.toLoc).toFunctor.map ((eB.hom.as.app ⟨W⟩).toNatTrans.app x) at h
    simpa only [Category.id_comp, Category.comp_id] using h
  -- For any `z : P.obj W`, extract `σ_z : a(g) ≅ b(g)` with `p.mapIso σ_z = t(g).iso`.
  have hz_src_fst : ∀ (W : Scheme.{u}ᵒᵖ) (z : P.obj W),
      ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z)⟩⟩).fst =
        ⟨⟨(qT.app W z : W.unop ⟶ T)⟩⟩ := fun W z => by
    apply ULift.ext; apply Discrete.ext
    have heq := ConcreteCategory.congr_hom
      (NatTrans.congr_app (equalizer.condition S.toSource S.toBase) W) (i.app W z)
    have hbase := ConcreteCategory.congr_hom (NatTrans.congr_app hi_base W) z
    exact heq.trans hbase
  have hz_src_snd : ∀ (W : Scheme.{u}ᵒᵖ) (z : P.obj W),
      ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z)⟩⟩).snd =
        ⟨⟨(qT.app W z : W.unop ⟶ T)⟩⟩ := fun W z => by
    apply ULift.ext; apply Discrete.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hi_base W) z
  let σ : ∀ (W : Scheme.{u}ᵒᵖ) (z : P.obj W),
      (a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z : W.unop ⟶ T)⟩⟩ ≅
        (b.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z : W.unop ⟶ T)⟩⟩ := fun W z =>
    (a.app ⟨W⟩).toFunctor.mapIso (eqToIso (hz_src_fst W z).symm) ≪≫
      ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z)⟩⟩).iso ≪≫
      (b.app ⟨W⟩).toFunctor.mapIso (eqToIso (hz_src_snd W z))
  have hσ_p : ∀ (W : Scheme.{u}ᵒᵖ) (z : P.obj W),
      (p.app ⟨W⟩).toFunctor.map (σ W z).hom =
        ((t.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z : W.unop ⟶ T)⟩⟩).iso.hom := fun W z => by
    have hUeq := hcomp W z
    -- Extract equality of `.iso.hom` from `hUeq` by transporting along `hz_src_fst` and `hz_src_snd`.
    let src := (S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z)⟩⟩
    have htrans : ∀ {f₁ f₂ : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩}
        {s₁ s₂ : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩}
        {i₁ : ((a ≫ p).app ⟨W⟩).toFunctor.obj f₁ ≅ ((b ≫ p).app ⟨W⟩).toFunctor.obj s₁}
        {i₂ : ((a ≫ p).app ⟨W⟩).toFunctor.obj f₂ ≅ ((b ≫ p).app ⟨W⟩).toFunctor.obj s₂}
        (h : (⟨f₁, s₁, i₁⟩ : CategoricalPullback ((a ≫ p).app ⟨W⟩).toFunctor ((b ≫ p).app ⟨W⟩).toFunctor) =
          ⟨f₂, s₂, i₂⟩)
        (hf : f₁ = f₂) (hs : s₁ = s₂),
        ((a ≫ p).app ⟨W⟩).toFunctor.map (eqToHom hf.symm) ≫ i₁.hom ≫
          ((b ≫ p).app ⟨W⟩).toFunctor.map (eqToHom hs) = i₂.hom := by
      rintro f₁ _ s₁ _ i₁ i₂ h rfl rfl
      cases h; simp
    have h2 := htrans hUeq (hz_src_fst W z) (hz_src_snd W z)
    dsimp only [σ, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
    simp only [Functor.map_comp]
    exact h2
  -- Define `R_equivObj` and `R_equiv`.
  let R_equivObj : ∀ (W : Scheme.{u}ᵒᵖ) (z : P.obj W),
      CategoricalPullback (δ.app ⟨W⟩).toFunctor (t.app ⟨W⟩).toFunctor := fun W z =>
    let g : W.unop ⟶ T := qT.app W z
    let ag : X.obj ⟨W⟩ := (a.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩
    { fst := ag
      snd := ⟨⟨g⟩⟩
      iso := CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (eA_iso W)).app ag)
        ((Cat.Hom.toNatIso (eB_iso W)).app ag ≪≫ σ W z)
        (by
          change (p.app ⟨W⟩).toFunctor.map ((eA.hom.as.app ⟨W⟩).toNatTrans.app ag) ≫
              ((t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩).iso.hom =
            ((δ.app ⟨W⟩).toFunctor.obj ag).iso.hom ≫
              (p.app ⟨W⟩).toFunctor.map ((eB.hom.as.app ⟨W⟩).toNatTrans.app ag ≫ (σ W z).hom)
          erw [Functor.map_comp, ← Category.assoc, hσ_p W z, ← hcompat_app W ag]
          rfl) }
  let R_equiv : ∀ (W : Scheme.{u}ᵒᵖ),
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨W⟩ ⥤
        CategoricalPullback (δ.app ⟨W⟩).toFunctor (t.app ⟨W⟩).toFunctor := fun W =>
    { obj := fun z => R_equivObj W z.down.as
      map := fun {z₁ z₂} f => eqToHom (congrArg (R_equivObj W) (Discrete.eq_of_hom f))
      map_id := fun z => by simp
      map_comp := fun f g => by simp }
  -- Helper: reconstruct an element of `P.obj W` from `g : W ⟶ T` and `τ : a(g) ≅ b(g)` with `p(τ) = t(g).iso`.
  have mkP : ∀ (W : Scheme.{u}ᵒᵖ) (g : W.unop ⟶ T)
      (τ : (a.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅ (b.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩)
      (hτ : (p.app ⟨W⟩).toFunctor.map τ.hom = ((t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩).iso.hom),
      ∃ z : P.obj W, (qT.app W z : W.unop ⟶ T) = g ∧
        (S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z)⟩⟩ =
          ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, τ⟩ := fun W g τ hτ => by
    let cS : CategoricalPullback (a.app ⟨W⟩).toFunctor (b.app ⟨W⟩).toFunctor := ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, τ⟩
    let yS : S.space.obj W := spaceRep_preimage S W cS
    have hyS : (S.equiv W).obj ⟨⟨yS⟩⟩ = cS := spaceRep_equiv_preimage S W cS
    have hyS_eq : (S.toSource.app W yS : W.unop ⟶ T) = S.toBase.app W yS := by
      change ((S.equiv W).obj ⟨⟨yS⟩⟩).fst.down.as = ((S.equiv W).obj ⟨⟨yS⟩⟩).snd.down.as
      rw [hyS]
    let yS_hom : yoneda.obj W.unop ⟶ S.isomSpace :=
      equalizer.lift (yonedaEquiv.symm yS) (by
        apply yonedaEquiv.injective
        change (S.toSource.app W ((yonedaEquiv.symm yS).app W (𝟙 W.unop)) : W.unop ⟶ T) =
          S.toBase.app W ((yonedaEquiv.symm yS).app W (𝟙 W.unop))
        have h1 : (yonedaEquiv.symm yS).app W (𝟙 W.unop) = yS := by simp [yonedaEquiv]
        rw [h1]
        exact hyS_eq)
    let xS : S.isomSpace.obj W := yS_hom.app W (𝟙 W.unop)
    have hxS_ι : (equalizer.ι S.toSource S.toBase).app W xS = yS := by
      change (yS_hom ≫ equalizer.ι S.toSource S.toBase).app W (𝟙 W.unop) = yS
      dsimp only [SpaceRep.isomSpace, yS_hom]
      rw [equalizer.lift_ι]
      simp [yonedaEquiv]
    have hx : (S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W xS⟩⟩ =
        ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, τ⟩ := by
      rw [hxS_ι, hyS]
    obtain ⟨z, hz⟩ := hLift W g τ xS hx hτ
    have hg : (qT.app W z : W.unop ⟶ T) = g := by
      rw [← ConcreteCategory.congr_hom (NatTrans.congr_app hi_base W) z]
      change ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z)⟩⟩).snd.down.as = g
      rw [hz, hx]
    exact ⟨z, hg, by rw [hz, hx]⟩
  -- Prove `R_equiv W` is an equivalence for every `W`.
  have hR_isEquiv : ∀ W : Scheme.{u}ᵒᵖ, (R_equiv W).IsEquivalence := fun W => by
    have : (R_equiv W).Full := by
      refine ⟨fun {z₁ z₂} f => ?_⟩
      rcases z₁ with ⟨⟨z₁⟩⟩
      rcases z₂ with ⟨⟨z₂⟩⟩
      have hg : (qT.app W z₁ : W.unop ⟶ T) = qT.app W z₂ := Discrete.eq_of_hom f.snd
      have hf_fst_eq : f.fst = (a.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg))) := by
        have hw_fst := congrArg CategoricalPullback.Hom.fst f.w
        have hf_snd : f.snd = eqToHom (ULift.ext (Discrete.ext hg)) := by cases f.snd; rfl
        have hw_fst' : ((δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p).app ⟨W⟩).toFunctor.map f.fst ≫
            (eA.hom.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₂ : W.unop ⟶ T)⟩⟩) =
            (eA.hom.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₁ : W.unop ⟶ T)⟩⟩) ≫
              (a.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg))) := by
          erw [hf_snd] at hw_fst; exact hw_fst
        have hnat := (eA.hom.as.app ⟨W⟩).toNatTrans.naturality f.fst
        have hcomb : (eA.hom.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₁ : W.unop ⟶ T)⟩⟩) ≫
            f.fst =
            (eA.hom.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₁ : W.unop ⟶ T)⟩⟩) ≫
              (a.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg))) := by
          erw [← hnat]
          exact hw_fst'
        have hinv := Cat.Hom.inv_hom_id_toNatTrans_app (eA_iso W)
          ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₁ : W.unop ⟶ T)⟩⟩)
        have h2 := congrArg (fun φ => (eA.inv.as.app ⟨W⟩).toNatTrans.app
          ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₁ : W.unop ⟶ T)⟩⟩) ≫ φ) hcomb
        erw [← Category.assoc, ← Category.assoc, hinv, Category.id_comp, Category.id_comp] at h2
        exact h2
      have hσ_eq : (a.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg))) ≫ (σ W z₂).hom =
          (σ W z₁).hom ≫ (b.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg))) := by
        have hw_snd := congrArg CategoricalPullback.Hom.snd f.w
        have hf_snd : f.snd = eqToHom (ULift.ext (Discrete.ext hg)) := by cases f.snd; rfl
        have hw_snd' : ((δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p).app ⟨W⟩).toFunctor.map f.fst ≫
            ((eB.hom.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₂ : W.unop ⟶ T)⟩⟩) ≫
              (σ W z₂).hom) =
            ((eB.hom.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₁ : W.unop ⟶ T)⟩⟩) ≫
              (σ W z₁).hom) ≫ (b.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg))) := by
          erw [hf_snd] at hw_snd; exact hw_snd
        have hnat := (eB.hom.as.app ⟨W⟩).toNatTrans.naturality f.fst
        have hcomb : (eB.hom.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₁ : W.unop ⟶ T)⟩⟩) ≫
            (a.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg))) ≫ (σ W z₂).hom =
            (eB.hom.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₁ : W.unop ⟶ T)⟩⟩) ≫
              (σ W z₁).hom ≫ (b.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg))) := by
          erw [← hf_fst_eq, ← Category.assoc, ← hnat, Category.assoc, hw_snd', Category.assoc]
        have hinv := Cat.Hom.inv_hom_id_toNatTrans_app (eB_iso W)
          ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₁ : W.unop ⟶ T)⟩⟩)
        have hcancel : ∀ {Y₀ : X.obj ⟨W⟩}
            (φ : (a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₁ : W.unop ⟶ T)⟩⟩ ⟶ Y₀),
            (eB.inv.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₁ : W.unop ⟶ T)⟩⟩) ≫
              (eB.hom.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₁ : W.unop ⟶ T)⟩⟩) ≫ φ = φ := by
          intro Y₀ φ; erw [← Category.assoc, hinv, Category.id_comp]
        exact (hcancel _).symm.trans ((congrArg (fun φ => (eB.inv.as.app ⟨W⟩).toNatTrans.app
          ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z₁ : W.unop ⟶ T)⟩⟩) ≫ φ) hcomb).trans (hcancel _))
      -- Deduce `i.app W z₁ = i.app W z₂`, hence `z₁ = z₂`.
      have hi_eq : i.app W z₁ = i.app W z₂ := by
        have hι_eq : (equalizer.ι S.toSource S.toBase).app W (i.app W z₁) =
            (equalizer.ι S.toSource S.toBase).app W (i.app W z₂) := by
          apply spaceRep_obj_injective S W
          apply catPullback_eq_of_iso
          refine CategoricalPullback.mkIso
            (eqToIso ((hz_src_fst W z₁).trans (ULift.ext (Discrete.ext hg)) |>.trans (hz_src_fst W z₂).symm))
            (eqToIso ((hz_src_snd W z₁).trans (ULift.ext (Discrete.ext hg)) |>.trans (hz_src_snd W z₂).symm)) ?_
          dsimp only [eqToIso.hom]
          have h1 := congrArg (fun φ => (a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z₁)) ≫
            φ ≫ (b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z₂).symm)) hσ_eq
          dsimp only [σ, Iso.trans_hom] at h1
          erw [Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom, Functor.mapIso_hom,
            eqToIso.hom, eqToIso.hom, eqToIso.hom, eqToIso.hom] at h1
          have hl_a : (a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z₁)) ≫
              (a.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg))) ≫
              (a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z₂).symm) =
              (a.app ⟨W⟩).toFunctor.map (eqToHom ((hz_src_fst W z₁).trans (ULift.ext (Discrete.ext hg)) |>.trans (hz_src_fst W z₂).symm)) := by
            erw [← Functor.map_comp, ← Functor.map_comp, eqToHom_trans, eqToHom_trans]
          have hl_b : (b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z₂)) ≫
              (b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z₂).symm) = 𝟙 _ := by
            erw [← Functor.map_comp, eqToHom_trans, eqToHom_refl]
            exact CategoryTheory.Functor.map_id _ _
          have hr_a : (a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z₁)) ≫
              (a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z₁).symm) = 𝟙 _ := by
            erw [← Functor.map_comp, eqToHom_trans, eqToHom_refl]
            exact CategoryTheory.Functor.map_id _ _
          have hr_b : (b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z₁)) ≫
              (b.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg))) ≫
              (b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z₂).symm) =
              (b.app ⟨W⟩).toFunctor.map (eqToHom ((hz_src_snd W z₁).trans (ULift.ext (Discrete.ext hg)) |>.trans (hz_src_snd W z₂).symm)) := by
            erw [← Functor.map_comp, ← Functor.map_comp, eqToHom_trans, eqToHom_trans]
          calc (a.app ⟨W⟩).toFunctor.map (eqToHom ((hz_src_fst W z₁).trans (ULift.ext (Discrete.ext hg)) |>.trans (hz_src_fst W z₂).symm)) ≫
                ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z₂)⟩⟩).iso.hom
              = ((a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z₁)) ≫
                  (a.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg))) ≫
                  (a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z₂).symm)) ≫
                  ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z₂)⟩⟩).iso.hom ≫ 𝟙 _ := by
                rw [hl_a, Category.comp_id]
            _ = (a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z₁)) ≫
                  ((a.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg))) ≫
                    ((a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z₂).symm) ≫
                      ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z₂)⟩⟩).iso.hom ≫
                      (b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z₂)))) ≫
                  (b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z₂).symm) := by
                rw [← hl_b]; simp only [Category.assoc]
            _ = (a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z₁)) ≫
                  (((a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z₁).symm) ≫
                      ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z₁)⟩⟩).iso.hom ≫
                      (b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z₁))) ≫
                    (b.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg)))) ≫
                  (b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z₂).symm) := h1
            _ = (𝟙 _ ≫ ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z₁)⟩⟩).iso.hom) ≫
                  ((b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z₁)) ≫
                    (b.app ⟨W⟩).toFunctor.map (eqToHom (ULift.ext (Discrete.ext hg))) ≫
                    (b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z₂).symm)) := by
                rw [← hr_a]; simp only [Category.assoc]
            _ = ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z₁)⟩⟩).iso.hom ≫
                  (b.app ⟨W⟩).toFunctor.map (eqToHom ((hz_src_snd W z₁).trans (ULift.ext (Discrete.ext hg)) |>.trans (hz_src_snd W z₂).symm)) := by
                rw [Category.id_comp, hr_b]
        have hhom : yonedaEquiv.symm (i.app W z₁) ≫ equalizer.ι S.toSource S.toBase =
            yonedaEquiv.symm (i.app W z₂) ≫ equalizer.ι S.toSource S.toBase := by
          apply yonedaEquiv.injective
          change (equalizer.ι S.toSource S.toBase).app W ((yonedaEquiv.symm (i.app W z₁)).app W (𝟙 W.unop)) =
            (equalizer.ι S.toSource S.toBase).app W ((yonedaEquiv.symm (i.app W z₂)).app W (𝟙 W.unop))
          have h1 : (yonedaEquiv.symm (i.app W z₁)).app W (𝟙 W.unop) = i.app W z₁ := by simp [yonedaEquiv]
          have h2 : (yonedaEquiv.symm (i.app W z₂)).app W (𝟙 W.unop) = i.app W z₂ := by simp [yonedaEquiv]
          rw [h1, h2]; exact hι_eq
        exact yonedaEquiv.symm.injective (cancel_mono (equalizer.ι S.toSource S.toBase) |>.mp hhom)
      have hz_eq : z₁ = z₂ := hi_inj W hi_eq
      subst hz_eq
      refine ⟨𝟙 _, ?_⟩
      ext
      · change 𝟙 _ = f.fst
        rw [hf_fst_eq]
        have htriv : ∀ {x : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩} (h : x = x),
            𝟙 ((a.app ⟨W⟩).toFunctor.obj x) = (a.app ⟨W⟩).toFunctor.map (eqToHom h) := fun h => by
          rw [eqToHom_refl, CategoryTheory.Functor.map_id]
        exact htriv _
      · cases f.snd; rfl
    have : (R_equiv W).Faithful :=
      ⟨fun {z₁ z₂} {f₁ f₂} _ => by cases f₁; cases f₂; rfl⟩
    have : (R_equiv W).EssSurj := by
      refine ⟨fun c => ?_⟩
      let x₀ : X.obj ⟨W⟩ := c.fst
      let g : W.unop ⟶ T := c.snd.down.as
      let α : x₀ ≅ (a.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩ :=
        ((Cat.Hom.toNatIso (eA_iso W)).app x₀).symm ≪≫
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p |>.app ⟨W⟩).toFunctor.mapIso c.iso
      let β : x₀ ≅ (b.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩ :=
        ((Cat.Hom.toNatIso (eB_iso W)).app x₀).symm ≪≫
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p |>.app ⟨W⟩).toFunctor.mapIso c.iso
      let τ : (a.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅ (b.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩ :=
        α.symm ≪≫ β
      have hτ : (p.app ⟨W⟩).toFunctor.map τ.hom = ((t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩).iso.hom := by
        have hcw := c.iso.hom.w
        have hc_inv : c.iso.inv.fst ≫ c.iso.hom.fst = 𝟙 _ :=
          congrArg CategoricalPullback.Hom.fst c.iso.inv_hom_id
        have heB_inv : (eB.hom.as.app ⟨W⟩).toNatTrans.app x₀ ≫ (eB.inv.as.app ⟨W⟩).toNatTrans.app x₀ = 𝟙 _ :=
          Cat.Hom.hom_inv_id_toNatTrans_app (eB_iso W) x₀
        -- `p(c.fst) ≫ t(g).iso = δ(x₀).iso ≫ p(c.snd)` and `p(eA_x₀) = δ(x₀).iso ≫ p(eB_x₀)`.
        have hstep : (p.app ⟨W⟩).toFunctor.map (c.iso.hom.fst) ≫
            ((t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩).iso.hom =
            (p.app ⟨W⟩).toFunctor.map ((eA.hom.as.app ⟨W⟩).toNatTrans.app x₀ ≫
              (eB.inv.as.app ⟨W⟩).toNatTrans.app x₀ ≫ c.iso.hom.snd) := by
          erw [hcw, Functor.map_comp, Functor.map_comp, hcompat_app W x₀, Category.assoc,
            ← Category.assoc ((p.app ⟨W⟩).toFunctor.map ((eB.hom.as.app ⟨W⟩).toNatTrans.app x₀)),
            ← Functor.map_comp, heB_inv, CategoryTheory.Functor.map_id, Category.id_comp]
          rfl
        have h2 := congrArg (fun φ => (p.app ⟨W⟩).toFunctor.map c.iso.inv.fst ≫ φ) hstep
        have hτ_hom : τ.hom = c.iso.inv.fst ≫ (eA.hom.as.app ⟨W⟩).toNatTrans.app x₀ ≫
            (eB.inv.as.app ⟨W⟩).toNatTrans.app x₀ ≫ c.iso.hom.snd := by
          change (c.iso.inv.fst ≫ (eA.hom.as.app ⟨W⟩).toNatTrans.app x₀) ≫
            ((eB.inv.as.app ⟨W⟩).toNatTrans.app x₀ ≫ c.iso.hom.snd) = _
          exact Category.assoc _ _ _
        rw [hτ_hom]
        have h3 : (p.app ⟨W⟩).toFunctor.map (c.iso.inv.fst ≫ (eA.hom.as.app ⟨W⟩).toNatTrans.app x₀ ≫
              (eB.inv.as.app ⟨W⟩).toNatTrans.app x₀ ≫ c.iso.hom.snd) =
            (p.app ⟨W⟩).toFunctor.map c.iso.inv.fst ≫
              (p.app ⟨W⟩).toFunctor.map c.iso.hom.fst ≫
              ((t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩).iso.hom :=
          (Functor.map_comp _ _ _).trans h2.symm
        erw [h3, ← Category.assoc, ← Functor.map_comp, hc_inv, CategoryTheory.Functor.map_id,
          Category.id_comp]
      obtain ⟨z, hz_g, hz_src⟩ := mkP W g τ hτ
      have hz_g' : (show (schemeStack T).toSchPseudofunctor.obj ⟨W⟩ from
          ⟨⟨(qT.app W z : W.unop ⟶ T)⟩⟩) = ⟨⟨g⟩⟩ := ULift.ext (Discrete.ext hz_g)
      have hσ_z : (a.app ⟨W⟩).toFunctor.map (eqToHom hz_g'.symm) ≫
          (σ W z).hom ≫ (b.app ⟨W⟩).toFunctor.map (eqToHom hz_g') = τ.hom := by
        dsimp only [σ, Iso.trans_hom]
        erw [Functor.mapIso_hom, Functor.mapIso_hom, eqToIso.hom, eqToIso.hom]
        have htrans : ∀ {f₁ f₂ : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩}
            {s₁ s₂ : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩}
            {i₁ : (a.app ⟨W⟩).toFunctor.obj f₁ ≅ (b.app ⟨W⟩).toFunctor.obj s₁}
            {i₂ : (a.app ⟨W⟩).toFunctor.obj f₂ ≅ (b.app ⟨W⟩).toFunctor.obj s₂}
            (h : (⟨f₁, s₁, i₁⟩ : CategoricalPullback (a.app ⟨W⟩).toFunctor (b.app ⟨W⟩).toFunctor) =
              ⟨f₂, s₂, i₂⟩)
            (hf : f₁ = f₂) (hs : s₁ = s₂),
            (a.app ⟨W⟩).toFunctor.map (eqToHom hf.symm) ≫ i₁.hom ≫
              (b.app ⟨W⟩).toFunctor.map (eqToHom hs) = i₂.hom := by
          rintro f₁ _ s₁ _ i₁ i₂ h rfl rfl
          cases h; simp
        have h1 := htrans hz_src ((hz_src_fst W z).trans hz_g') ((hz_src_snd W z).trans hz_g')
        have h2a : (a.app ⟨W⟩).toFunctor.map (eqToHom hz_g'.symm) ≫
            (a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z).symm) =
            (a.app ⟨W⟩).toFunctor.map (eqToHom ((hz_src_fst W z).trans hz_g').symm) := by
          erw [← Functor.map_comp, eqToHom_trans]
        have h2b : (b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z)) ≫
            (b.app ⟨W⟩).toFunctor.map (eqToHom hz_g') =
            (b.app ⟨W⟩).toFunctor.map (eqToHom ((hz_src_snd W z).trans hz_g')) := by
          erw [← Functor.map_comp, eqToHom_trans]
        rw [← Category.assoc, ← Category.assoc, h2a, Category.assoc, Category.assoc, h2b]
        exact h1
      refine ⟨⟨⟨z⟩⟩, ⟨?_⟩⟩
      refine CategoricalPullback.mkIso
        ((a.app ⟨W⟩).toFunctor.mapIso (eqToIso hz_g') ≪≫ α.symm)
        (eqToIso hz_g') ?_
      apply CategoricalPullback.Hom.ext
      · change ((δ.app ⟨W⟩).toFunctor.map
            ((a.app ⟨W⟩).toFunctor.map (eqToHom hz_g') ≫ α.inv)).fst ≫
            c.iso.hom.fst =
          (eA.hom.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z : W.unop ⟶ T)⟩⟩) ≫
            (a.app ⟨W⟩).toFunctor.map (eqToHom hz_g')
        have hnat := (eA.hom.as.app ⟨W⟩).toNatTrans.naturality
          ((a.app ⟨W⟩).toFunctor.map (eqToHom hz_g') ≫ α.inv)
        have hfst_map : ((δ.app ⟨W⟩).toFunctor.map
            ((a.app ⟨W⟩).toFunctor.map (eqToHom hz_g') ≫ α.inv)).fst =
            ((δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p).app ⟨W⟩).toFunctor.map
              ((a.app ⟨W⟩).toFunctor.map (eqToHom hz_g') ≫ α.inv) := rfl
        have heA_inv : (eA.hom.as.app ⟨W⟩).toNatTrans.app x₀ ≫ (eA.inv.as.app ⟨W⟩).toNatTrans.app x₀ = 𝟙 _ :=
          Cat.Hom.hom_inv_id_toNatTrans_app (eA_iso W) x₀
        have haux : ∀ {C : Type (u + 1)} [Category.{u} C] {o0 o1 o2 o3 o4 : C}
            (f1 : o0 ⟶ o1) (eA_h : o1 ⟶ o2) (eA_i : o2 ⟶ o1) (c_h : o1 ⟶ o3)
            (eA_z : o0 ⟶ o4) (a_eq : o4 ⟶ o3) (α_i : o3 ⟶ o2),
            f1 ≫ eA_h = eA_z ≫ a_eq ≫ α_i → eA_h ≫ eA_i = 𝟙 o1 → α_i ≫ (eA_i ≫ c_h) = 𝟙 o3 →
            f1 ≫ c_h = eA_z ≫ a_eq := by
          intro C _ o0 o1 o2 o3 o4 f1 eA_h eA_i c_h eA_z a_eq α_i hn hi hα
          calc f1 ≫ c_h = f1 ≫ (eA_h ≫ eA_i) ≫ c_h := by rw [hi, Category.id_comp]
            _ = (f1 ≫ eA_h) ≫ (eA_i ≫ c_h) := by simp only [Category.assoc]
            _ = (eA_z ≫ a_eq ≫ α_i) ≫ (eA_i ≫ c_h) := by rw [hn]
            _ = eA_z ≫ a_eq ≫ (α_i ≫ (eA_i ≫ c_h)) := by simp only [Category.assoc]
            _ = eA_z ≫ a_eq := by rw [hα, Category.comp_id]
        rw [hfst_map]
        exact haux _ _ _ _ _ _ _ hnat heA_inv α.inv_hom_id
      · change ((δ.app ⟨W⟩).toFunctor.map
            ((a.app ⟨W⟩).toFunctor.map (eqToHom hz_g') ≫ α.inv)).snd ≫
            c.iso.hom.snd =
          ((eB.hom.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨(qT.app W z : W.unop ⟶ T)⟩⟩) ≫
            (σ W z).hom) ≫
            (b.app ⟨W⟩).toFunctor.map (eqToHom hz_g')
        have hnat := (eB.hom.as.app ⟨W⟩).toNatTrans.naturality
          ((a.app ⟨W⟩).toFunctor.map (eqToHom hz_g') ≫ α.inv)
        have hsnd_map : ((δ.app ⟨W⟩).toFunctor.map
            ((a.app ⟨W⟩).toFunctor.map (eqToHom hz_g') ≫ α.inv)).snd =
            ((δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p).app ⟨W⟩).toFunctor.map
              ((a.app ⟨W⟩).toFunctor.map (eqToHom hz_g') ≫ α.inv) := rfl
        have heB_inv : (eB.hom.as.app ⟨W⟩).toNatTrans.app x₀ ≫ (eB.inv.as.app ⟨W⟩).toNatTrans.app x₀ = 𝟙 _ :=
          Cat.Hom.hom_inv_id_toNatTrans_app (eB_iso W) x₀
        have hτ_eq : (a.app ⟨W⟩).toFunctor.map (eqToHom hz_g') ≫
            α.inv ≫ ((eB.inv.as.app ⟨W⟩).toNatTrans.app x₀ ≫ c.iso.hom.snd) =
            (σ W z).hom ≫ (b.app ⟨W⟩).toFunctor.map (eqToHom hz_g') := by
          have h2 := congrArg (fun φ => (a.app ⟨W⟩).toFunctor.map (eqToHom hz_g') ≫ φ) hσ_z
          erw [← Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
            CategoryTheory.Functor.map_id, Category.id_comp] at h2
          exact h2.symm
        have haux : ∀ {C : Type (u + 1)} [Category.{u} C] {o0 o1 o2 o3 o4 o5 o6 : C}
            (f1 : o0 ⟶ o1) (eB_h : o1 ⟶ o2) (eB_i : o2 ⟶ o1) (c_h : o1 ⟶ o3)
            (eB_z : o0 ⟶ o4) (a_eq : o4 ⟶ o5) (α_i : o5 ⟶ o2) (σ_h : o4 ⟶ o6) (b_eq : o6 ⟶ o3),
            f1 ≫ eB_h = eB_z ≫ a_eq ≫ α_i → eB_h ≫ eB_i = 𝟙 o1 →
            a_eq ≫ α_i ≫ (eB_i ≫ c_h) = σ_h ≫ b_eq →
            f1 ≫ c_h = (eB_z ≫ σ_h) ≫ b_eq := by
          intro C _ o0 o1 o2 o3 o4 o5 o6 f1 eB_h eB_i c_h eB_z a_eq α_i σ_h b_eq hn hi hτe
          calc f1 ≫ c_h = f1 ≫ (eB_h ≫ eB_i) ≫ c_h := by rw [hi, Category.id_comp]
            _ = (f1 ≫ eB_h) ≫ (eB_i ≫ c_h) := by simp only [Category.assoc]
            _ = (eB_z ≫ a_eq ≫ α_i) ≫ (eB_i ≫ c_h) := by rw [hn]
            _ = eB_z ≫ (a_eq ≫ α_i ≫ (eB_i ≫ c_h)) := by simp only [Category.assoc]
            _ = eB_z ≫ (σ_h ≫ b_eq) := by rw [hτe]
            _ = (eB_z ≫ σ_h) ≫ b_eq := (Category.assoc _ _ _).symm
        rw [hsnd_map]
        exact haux _ _ _ _ _ _ _ _ _ hnat heB_inv hτ_eq
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  -- Build `R : SpaceRep δ t` with `R.naturality`.
  let R : SpaceRep δ t :=
    { space := P
      isAlgebraicSpace := hP_alg
      equiv := R_equiv
      isEquivalence := hR_isEquiv
      naturality := fun {W W'} u => NatIso.ofComponents (fun z =>
        let g : W.unop ⟶ T := qT.app W z.down.as
        let g' : W'.unop ⟶ T := qT.app W' (P.map u z.down.as)
        have hg_nat : g' = u.unop ≫ g := ConcreteCategory.congr_hom (qT.naturality u) z.down.as
        let e_g : (show (schemeStack T).toSchPseudofunctor.obj ⟨W'⟩ from ⟨⟨g'⟩⟩) =
            ⟨⟨u.unop ≫ g⟩⟩ := ULift.ext (Discrete.ext hg_nat)
        CategoricalPullback.mkIso
          ((a.app ⟨W'⟩).toFunctor.mapIso (eqToIso e_g) ≪≫
            (Cat.Hom.toNatIso (a.naturality u.toLoc)).app ⟨⟨g⟩⟩)
          (eqToIso e_g)
          (by
            have hinv_fst : ((t.naturality u.toLoc).hom.toNatTrans.app
                  (show (schemeStack T).toSchPseudofunctor.obj ⟨W⟩ from ⟨⟨g⟩⟩)).fst ≫
                ((t.naturality u.toLoc).inv.toNatTrans.app
                  (show (schemeStack T).toSchPseudofunctor.obj ⟨W⟩ from ⟨⟨g⟩⟩)).fst = 𝟙 _ :=
              congrArg CategoricalPullback.Hom.fst
                (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc) ⟨⟨g⟩⟩)
            have hσ_nat : (a.app ⟨W'⟩).toFunctor.map (eqToHom e_g) ≫
                (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩ ≫
                (X.map u.toLoc).toFunctor.map (σ W z.down.as).hom ≫
                (b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨g⟩⟩ =
                (σ W' (P.map u z.down.as)).hom ≫ (b.app ⟨W'⟩).toFunctor.map (eqToHom e_g) := by
              have hι_nat : (equalizer.ι S.toSource S.toBase).app W' (i.app W' (P.map u z.down.as)) =
                  S.space.map u ((equalizer.ι S.toSource S.toBase).app W (i.app W z.down.as)) := by
                have hi_nat : i.app W' (P.map u z.down.as) = S.isomSpace.map u (i.app W z.down.as) :=
                  ConcreteCategory.congr_hom (i.naturality u) z.down.as
                rw [hi_nat]
                exact ConcreteCategory.congr_hom ((equalizer.ι S.toSource S.toBase).naturality u) (i.app W z.down.as)
              have hSeq := spaceRep_map_equiv S u ((equalizer.ι S.toSource S.toBase).app W (i.app W z.down.as))
              rw [← hι_nat] at hSeq
              have htrans : ∀ {f₁ f₂ : (schemeStack T).toSchPseudofunctor.obj ⟨W'⟩}
                  {s₁ s₂ : (schemeStack T).toSchPseudofunctor.obj ⟨W'⟩}
                  {i₁ : (a.app ⟨W'⟩).toFunctor.obj f₁ ≅ (b.app ⟨W'⟩).toFunctor.obj s₁}
                  {i₂ : (a.app ⟨W'⟩).toFunctor.obj f₂ ≅ (b.app ⟨W'⟩).toFunctor.obj s₂}
                  (h : (⟨f₁, s₁, i₁⟩ : CategoricalPullback (a.app ⟨W'⟩).toFunctor (b.app ⟨W'⟩).toFunctor) =
                    ⟨f₂, s₂, i₂⟩)
                  (hf : f₁ = f₂) (hs : s₁ = s₂),
                  (a.app ⟨W'⟩).toFunctor.map (eqToHom hf.symm) ≫ i₁.hom ≫
                    (b.app ⟨W'⟩).toFunctor.map (eqToHom hs) = i₂.hom := by
                rintro f₁ _ s₁ _ i₁ i₂ h rfl rfl
                cases h; simp
              have h1 := htrans hSeq
                ((hz_src_fst W' (P.map u z.down.as)).trans e_g |>.trans
                  (congrArg ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj (hz_src_fst W z.down.as).symm))
                ((hz_src_snd W' (P.map u z.down.as)).trans e_g |>.trans
                  (congrArg ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj (hz_src_snd W z.down.as).symm))
              dsimp only [TauCeti.Stack.twoFiberProduct.map, TauCeti.Stack.twoFiberProduct.mapIso_hom] at h1
              have ha_nat_eq := (a.naturality u.toLoc).hom.toNatTrans.naturality (eqToHom (hz_src_fst W z.down.as).symm)
              have hb_nat_eq := (b.naturality u.toLoc).inv.toNatTrans.naturality (eqToHom (hz_src_snd W z.down.as))
              dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map, Functor.comp_obj] at ha_nat_eq hb_nat_eq
              change (a.app ⟨W'⟩).toFunctor.map (eqToHom e_g) ≫
                  (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩ ≫
                  (X.map u.toLoc).toFunctor.map
                    ((a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z.down.as).symm) ≫
                      ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z.down.as)⟩⟩).iso.hom ≫
                      (b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z.down.as))) ≫
                  (b.naturality u.toLoc).inv.toNatTrans.app ⟨⟨g⟩⟩ =
                ((a.app ⟨W'⟩).toFunctor.map (eqToHom (hz_src_fst W' (P.map u z.down.as)).symm) ≫
                  ((S.equiv W').obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W' (i.app W' (P.map u z.down.as))⟩⟩).iso.hom ≫
                  (b.app ⟨W'⟩).toFunctor.map (eqToHom (hz_src_snd W' (P.map u z.down.as)))) ≫
                  (b.app ⟨W'⟩).toFunctor.map (eqToHom e_g)
              have h_mapX : (X.map u.toLoc).toFunctor.map
                    ((a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z.down.as).symm) ≫
                      ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z.down.as)⟩⟩).iso.hom ≫
                      (b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z.down.as))) =
                  (X.map u.toLoc).toFunctor.map ((a.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_fst W z.down.as).symm)) ≫
                    (X.map u.toLoc).toFunctor.map (((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z.down.as)⟩⟩).iso.hom) ≫
                    (X.map u.toLoc).toFunctor.map ((b.app ⟨W⟩).toFunctor.map (eqToHom (hz_src_snd W z.down.as))) := by
                simp only [Functor.map_comp]
              rw [h_mapX]
              have h_a_comb : (a.app ⟨W'⟩).toFunctor.map (eqToHom e_g) ≫
                  (a.app ⟨W'⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom (hz_src_fst W z.down.as).symm)) ≫
                  (a.app ⟨W'⟩).toFunctor.map (eqToHom ((hz_src_fst W' (P.map u z.down.as)).trans e_g |>.trans
                    (congrArg ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj (hz_src_fst W z.down.as).symm)).symm) =
                  (a.app ⟨W'⟩).toFunctor.map (eqToHom (hz_src_fst W' (P.map u z.down.as)).symm) := by
                have hmap_a : ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom (hz_src_fst W z.down.as).symm) =
                    eqToHom (congrArg ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj (hz_src_fst W z.down.as).symm) := by
                  have : ∀ {x₁ x₂ : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩} (h : x₁ = x₂),
                      ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom h) =
                      eqToHom (congrArg ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj h) := by
                    rintro x₁ _ rfl; simp
                  exact this _
                rw [hmap_a]
                erw [← Functor.map_comp, ← Functor.map_comp, eqToHom_trans, eqToHom_trans]
              have h_b_comb : (b.app ⟨W'⟩).toFunctor.map (eqToHom ((hz_src_snd W' (P.map u z.down.as)).trans e_g |>.trans
                    (congrArg ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj (hz_src_snd W z.down.as).symm))) ≫
                  (b.app ⟨W'⟩).toFunctor.map (((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom (hz_src_snd W z.down.as))) =
                  (b.app ⟨W'⟩).toFunctor.map (eqToHom (hz_src_snd W' (P.map u z.down.as))) ≫
                    (b.app ⟨W'⟩).toFunctor.map (eqToHom e_g) := by
                have hmap_b : ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom (hz_src_snd W z.down.as)) =
                    eqToHom (congrArg ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj (hz_src_snd W z.down.as)) := by
                  have : ∀ {x₁ x₂ : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩} (h : x₁ = x₂),
                      ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.map (eqToHom h) =
                      eqToHom (congrArg ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj h) := by
                    rintro x₁ _ rfl; simp
                  exact this _
                rw [hmap_b]
                erw [← Functor.map_comp, ← Functor.map_comp, eqToHom_trans, eqToHom_trans]
                rfl
              have haux_σ : ∀ {C : Type (u + 1)} [Category.{u} C]
                  {o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 : C}
                  (a_eg : o0 ⟶ o1) (a_nat_g : o1 ⟶ o2) (X_a : o2 ⟶ o3) (X_iso : o3 ⟶ o4) (X_b : o4 ⟶ o5) (b_nat_g : o5 ⟶ o6)
                  (a_u : o1 ⟶ o7) (a_nat_s : o7 ⟶ o3) (b_nat_s : o4 ⟶ o8) (b_u : o8 ⟶ o6)
                  (a_tr : o7 ⟶ o9) (iso' : o9 ⟶ o10) (b_tr : o10 ⟶ o8)
                  (a_z' : o0 ⟶ o9) (b_z' : o10 ⟶ o11) (b_eg : o11 ⟶ o6),
                  a_u ≫ a_nat_s = a_nat_g ≫ X_a →
                  X_b ≫ b_nat_g = b_nat_s ≫ b_u →
                  a_tr ≫ iso' ≫ b_tr = a_nat_s ≫ X_iso ≫ b_nat_s →
                  a_eg ≫ a_u ≫ a_tr = a_z' →
                  b_tr ≫ b_u = b_z' ≫ b_eg →
                  a_eg ≫ a_nat_g ≫ (X_a ≫ X_iso ≫ X_b) ≫ b_nat_g = (a_z' ≫ iso' ≫ b_z') ≫ b_eg := by
                intro C _ o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 a_eg a_nat_g X_a X_iso X_b b_nat_g
                  a_u a_nat_s b_nat_s b_u a_tr iso' b_tr a_z' b_z' b_eg hna hnb h1i hac hbc
                calc a_eg ≫ a_nat_g ≫ (X_a ≫ X_iso ≫ X_b) ≫ b_nat_g
                    = a_eg ≫ (a_nat_g ≫ X_a) ≫ X_iso ≫ (X_b ≫ b_nat_g) := by simp only [Category.assoc]
                  _ = a_eg ≫ (a_u ≫ a_nat_s) ≫ X_iso ≫ (b_nat_s ≫ b_u) := by rw [← hna, hnb]
                  _ = a_eg ≫ a_u ≫ (a_nat_s ≫ X_iso ≫ b_nat_s) ≫ b_u := by simp only [Category.assoc]
                  _ = a_eg ≫ a_u ≫ (a_tr ≫ iso' ≫ b_tr) ≫ b_u := by rw [← h1i]
                  _ = (a_eg ≫ a_u ≫ a_tr) ≫ iso' ≫ (b_tr ≫ b_u) := by simp only [Category.assoc]
                  _ = a_z' ≫ iso' ≫ (b_z' ≫ b_eg) := by rw [hac, hbc]
                  _ = (a_z' ≫ iso' ≫ b_z') ≫ b_eg := by simp only [Category.assoc]
              exact haux_σ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha_nat_eq hb_nat_eq h1 h_a_comb h_b_comb
            apply CategoricalPullback.Hom.ext
            · change ((δ.app ⟨W'⟩).toFunctor.map
                  ((a.app ⟨W'⟩).toFunctor.map (eqToHom e_g) ≫ (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩)).fst ≫
                ((δ.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩)).fst ≫
                (X.map u.toLoc).toFunctor.map ((eA.hom.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩)) ≫
                ((t.naturality u.toLoc).inv.toNatTrans.app ⟨⟨g⟩⟩).fst =
                (eA.hom.as.app ⟨W'⟩).toNatTrans.app ((a.app ⟨W'⟩).toFunctor.obj ⟨⟨g'⟩⟩) ≫
                  (a.app ⟨W'⟩).toFunctor.map (eqToHom e_g)
              have hnat := (eA.hom.as.app ⟨W'⟩).toNatTrans.naturality
                ((a.app ⟨W'⟩).toFunctor.map (eqToHom e_g) ≫ (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩)
              have hfst_map : ((δ.app ⟨W'⟩).toFunctor.map
                  ((a.app ⟨W'⟩).toFunctor.map (eqToHom e_g) ≫ (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩)).fst =
                  ((δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p).app ⟨W'⟩).toFunctor.map
                    ((a.app ⟨W'⟩).toFunctor.map (eqToHom e_g) ≫ (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩) := rfl
              rw [hfst_map]
              have haux : ∀ {C : Type (u + 1)} [Category.{u} C] {o0 o1 o2 o3 o4 o5 : C}
                  (δ_f : o0 ⟶ o1) (δ_nat : o1 ⟶ o2) (X_eA : o2 ⟶ o3) (t_inv : o3 ⟶ o4)
                  (eA_X : o1 ⟶ o3) (eA_g' : o0 ⟶ o5) (a_eq : o5 ⟶ o4) (a_nat : o4 ⟶ o3),
                  eA_X = δ_nat ≫ X_eA →
                  δ_f ≫ eA_X = eA_g' ≫ a_eq ≫ a_nat →
                  a_nat ≫ t_inv = 𝟙 o4 →
                  δ_f ≫ δ_nat ≫ X_eA ≫ t_inv = eA_g' ≫ a_eq := by
                intro C _ o0 o1 o2 o3 o4 o5 δ_f δ_nat X_eA t_inv eA_X eA_g' a_eq a_nat h1 h2 h3
                calc δ_f ≫ δ_nat ≫ X_eA ≫ t_inv
                    = (δ_f ≫ (δ_nat ≫ X_eA)) ≫ t_inv := by simp only [Category.assoc]
                  _ = (δ_f ≫ eA_X) ≫ t_inv := by rw [← h1]
                  _ = (eA_g' ≫ a_eq ≫ a_nat) ≫ t_inv := by rw [h2]
                  _ = eA_g' ≫ a_eq ≫ (a_nat ≫ t_inv) := by simp only [Category.assoc]
                  _ = eA_g' ≫ a_eq := by rw [h3, Category.comp_id]
              have ha_inv : (a.naturality u.toLoc).hom.toNatTrans.app
                    (show (schemeStack T).toSchPseudofunctor.obj ⟨W⟩ from ⟨⟨g⟩⟩) ≫
                  ((t.naturality u.toLoc).inv.toNatTrans.app
                    (show (schemeStack T).toSchPseudofunctor.obj ⟨W⟩ from ⟨⟨g⟩⟩)).fst = 𝟙 _ := by
                rw [ha_nat_hom u ⟨⟨g⟩⟩]; exact hinv_fst
              exact haux _ _ _ _ _ _ _ _ (heA_nat u ((a.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩)) hnat ha_inv
            · change ((δ.app ⟨W'⟩).toFunctor.map
                  ((a.app ⟨W'⟩).toFunctor.map (eqToHom e_g) ≫ (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩)).snd ≫
                ((δ.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩)).snd ≫
                (X.map u.toLoc).toFunctor.map
                  ((eB.hom.as.app ⟨W⟩).toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩) ≫ (σ W z.down.as).hom) ≫
                ((t.naturality u.toLoc).inv.toNatTrans.app ⟨⟨g⟩⟩).snd =
                ((eB.hom.as.app ⟨W'⟩).toNatTrans.app ((a.app ⟨W'⟩).toFunctor.obj ⟨⟨g'⟩⟩) ≫
                  (σ W' (P.map u z.down.as)).hom) ≫
                  (b.app ⟨W'⟩).toFunctor.map (eqToHom e_g)
              have hnat := (eB.hom.as.app ⟨W'⟩).toNatTrans.naturality
                ((a.app ⟨W'⟩).toFunctor.map (eqToHom e_g) ≫ (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩)
              have hsnd_map : ((δ.app ⟨W'⟩).toFunctor.map
                  ((a.app ⟨W'⟩).toFunctor.map (eqToHom e_g) ≫ (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩)).snd =
                  ((δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p).app ⟨W'⟩).toFunctor.map
                    ((a.app ⟨W'⟩).toFunctor.map (eqToHom e_g) ≫ (a.naturality u.toLoc).hom.toNatTrans.app ⟨⟨g⟩⟩) := rfl
              erw [hsnd_map, Functor.map_comp (X.map u.toLoc).toFunctor, ← hb_nat_inv u ⟨⟨g⟩⟩]
              have haux : ∀ {C : Type (u + 1)} [Category.{u} C] {o0 o1 o2 o3 o4 o5 o6 o7 o8 : C}
                  (δ_f : o0 ⟶ o1) (δ_nat : o1 ⟶ o2) (X_eB : o2 ⟶ o3) (X_σ : o3 ⟶ o4) (b_inv : o4 ⟶ o5)
                  (eB_X : o1 ⟶ o3) (eB_g' : o0 ⟶ o6) (a_eq : o6 ⟶ o7) (a_nat : o7 ⟶ o3)
                  (σ' : o6 ⟶ o8) (b_eq : o8 ⟶ o5),
                  eB_X = δ_nat ≫ X_eB →
                  δ_f ≫ eB_X = eB_g' ≫ a_eq ≫ a_nat →
                  a_eq ≫ a_nat ≫ X_σ ≫ b_inv = σ' ≫ b_eq →
                  δ_f ≫ δ_nat ≫ (X_eB ≫ X_σ) ≫ b_inv = (eB_g' ≫ σ') ≫ b_eq := by
                intro C _ o0 o1 o2 o3 o4 o5 o6 o7 o8 δ_f δ_nat X_eB X_σ b_inv eB_X eB_g' a_eq a_nat σ' b_eq h1 h2 h3
                calc δ_f ≫ δ_nat ≫ (X_eB ≫ X_σ) ≫ b_inv
                    = (δ_f ≫ (δ_nat ≫ X_eB)) ≫ X_σ ≫ b_inv := by simp only [Category.assoc]
                  _ = (δ_f ≫ eB_X) ≫ X_σ ≫ b_inv := by rw [← h1]
                  _ = (eB_g' ≫ a_eq ≫ a_nat) ≫ X_σ ≫ b_inv := by rw [h2]
                  _ = eB_g' ≫ (a_eq ≫ a_nat ≫ X_σ ≫ b_inv) := by simp only [Category.assoc]
                  _ = eB_g' ≫ (σ' ≫ b_eq) := by rw [h3]
                  _ = (eB_g' ≫ σ') ≫ b_eq := (Category.assoc _ _ _).symm
              exact haux _ _ _ _ _ _ _ _ _ _ _ (heB_nat u ((a.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩)) hnat hσ_nat ))
        (fun {z₁ z₂} f => by
          rcases z₁ with ⟨⟨z₁⟩⟩; rcases z₂ with ⟨⟨z₂⟩⟩
          rcases f with ⟨f⟩; cases f
          apply CategoricalPullback.Hom.ext
          · change 𝟙 _ ≫ _ = _ ≫ (X.map u.toLoc).toFunctor.map (𝟙 _)
            erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
          · have hsub : ∀ {A B : (schemeStack T).toSchPseudofunctor.obj ⟨W'⟩} (m₁ m₂ : A ⟶ B), m₁ = m₂ := by
              intro A B m₁ m₂; cases m₁; cases m₂; rfl
            exact hsub _ _) }
  have hR_toBase : R.toBase = qT := by ext W z; rfl
  exact ⟨R, rfl, by simpa only [eqToHom_refl, Category.id_comp] using hR_toBase.symm⟩

/-- Given representations of the two full products of the test scheme with itself, the
relative diagonal test is represented by the pullback of the map on Isom spaces induced
by `p` along the section given by the comparison isomorphism of `t`. -/
@[blueprint "relative_diagonal_test_isom_pullback_core"]
theorem relativeDiagonalTest_isomPullback_core
    {X Y : TauCeti.AlgebraicGeometry.SchPseudofunctor.{u}}
    (p : X.StrongTrans Y)
    (δ : X ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p p)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst p p ≅ 𝟙 X)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd p p ≅ 𝟙 X)
    (hcompat : eA.hom ▷ p = (α_ δ (TauCeti.Stack.twoFiberProduct.fst p p) p).hom ≫
      δ ◁ (twoFibreProductComm p p).hom ≫
        (α_ δ (TauCeti.Stack.twoFiberProduct.snd p p) p).inv ≫ eB.hom ▷ p)
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} p p) :
    let a := t ≫ TauCeti.Stack.twoFiberProduct.fst p p
    let b := t ≫ TauCeti.Stack.twoFiberProduct.snd p p
    ∀ (S : SpaceRep a b) (U : SpaceRep (a ≫ p) (b ≫ p)),
    ∃ (m : S.isomSpace ⟶ U.isomSpace)
      (s : yoneda.obj T ⟶ U.isomSpace) (R : SpaceRep δ t)
      (i : R.space ⟶ S.isomSpace),
      m ≫ U.isomToBase = S.isomToBase ∧
      s ≫ U.isomToBase = 𝟙 _ ∧
      (∀ (W : Scheme.{u}ᵒᵖ) (x : S.isomSpace.obj W),
        let source := (S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩
        (U.equiv W).obj ⟨⟨(equalizer.ι U.toSource U.toBase).app W (m.app W x)⟩⟩ =
          ⟨source.fst, source.snd, (p.app ⟨W⟩).toFunctor.mapIso source.iso⟩) ∧
      (∀ (W : Scheme.{u}ᵒᵖ) (g : W.unop ⟶ T),
        let test := (t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩
        (U.equiv W).obj ⟨⟨(equalizer.ι U.toSource U.toBase).app W (s.app W g)⟩⟩ =
          ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, test.iso⟩) ∧
      IsPullback i R.toBase m s := by
  intro a b S U
  -- Helpers for naturality of `a = t ≫ fst`, `b = t ≫ snd`, `a ≫ p`, `b ≫ p`.
  have ha_nat_hom : ∀ {W W' : Scheme.{u}ᵒᵖ} (u : W ⟶ W')
      (g : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩),
      (a.naturality u.toLoc).hom.toNatTrans.app g =
        ((t.naturality u.toLoc).hom.toNatTrans.app g).fst := fun {W W'} u g => by
    rw [CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app t (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) u.toLoc g]
    exact Category.comp_id _
  have hb_nat_inv : ∀ {W W' : Scheme.{u}ᵒᵖ} (u : W ⟶ W')
      (g : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩),
      (b.naturality u.toLoc).inv.toNatTrans.app g =
        ((t.naturality u.toLoc).inv.toNatTrans.app g).snd := fun {W W'} u g => by
    rw [vcomp_naturality_inv_app t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) u g]
    exact Category.id_comp _
  have hap_nat_hom : ∀ {W W' : Scheme.{u}ᵒᵖ} (u : W ⟶ W')
      (g : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩),
      ((a ≫ p).naturality u.toLoc).hom.toNatTrans.app g =
        (p.app ⟨W'⟩).toFunctor.map ((a.naturality u.toLoc).hom.toNatTrans.app g) ≫
          (p.naturality u.toLoc).hom.toNatTrans.app ((a.app ⟨W⟩).toFunctor.obj g) :=
    fun u g => CategoryTheory.Pseudofunctor.StrongTrans.comp_naturality_hom_app a p u.toLoc g
  have hbp_nat_inv : ∀ {W W' : Scheme.{u}ᵒᵖ} (u : W ⟶ W')
      (g : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩),
      ((b ≫ p).naturality u.toLoc).inv.toNatTrans.app g =
        (p.naturality u.toLoc).inv.toNatTrans.app ((b.app ⟨W⟩).toFunctor.obj g) ≫
          (p.app ⟨W'⟩).toFunctor.map ((b.naturality u.toLoc).inv.toNatTrans.app g) :=
    fun u g => vcomp_naturality_inv_app b p u g
  -- Step 1: Build `m : S.isomSpace ⟶ U.isomSpace`.
  let mObj : ∀ (W : Scheme.{u}ᵒᵖ) (x : S.isomSpace.obj W),
      CategoricalPullback ((a ≫ p).app ⟨W⟩).toFunctor ((b ≫ p).app ⟨W⟩).toFunctor :=
    fun W x =>
      let src := (S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩
      ⟨src.fst, src.snd, (p.app ⟨W⟩).toFunctor.mapIso src.iso⟩
  let m₀ : S.isomSpace ⟶ U.space :=
    { app := fun W => TypeCat.ofHom fun x => spaceRep_preimage U W (mObj W x)
      naturality := fun W W' u => by
        ext x
        apply spaceRep_obj_injective U W'
        change (U.equiv W').obj ⟨⟨spaceRep_preimage U W' (mObj W' (S.isomSpace.map u x))⟩⟩ =
          (U.equiv W').obj ⟨⟨U.space.map u (spaceRep_preimage U W (mObj W x))⟩⟩
        rw [spaceRep_equiv_preimage, spaceRep_map_equiv, spaceRep_equiv_preimage]
        have hι_nat : (equalizer.ι S.toSource S.toBase).app W' (S.isomSpace.map u x) =
            S.space.map u ((equalizer.ι S.toSource S.toBase).app W x) :=
          ConcreteCategory.congr_hom ((equalizer.ι S.toSource S.toBase).naturality u) x
        have hS_map := spaceRep_map_equiv S u ((equalizer.ι S.toSource S.toBase).app W x)
        have hsrc_eq : (S.equiv W').obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W' (S.isomSpace.map u x)⟩⟩ =
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b u).obj
              ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩) := by
          rw [hι_nat]; exact hS_map
        dsimp only [mObj]
        rw [hsrc_eq]
        dsimp only [TauCeti.Stack.twoFiberProduct.map]
        congr 1
        ext
        change (p.app ⟨W'⟩).toFunctor.map
            ((a.naturality u.toLoc).hom.toNatTrans.app
                ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩).fst ≫
              (X.map u.toLoc).toFunctor.map
                ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩).iso.hom ≫
              (b.naturality u.toLoc).inv.toNatTrans.app
                ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩).snd) =
          ((a ≫ p).naturality u.toLoc).hom.toNatTrans.app
              ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩).fst ≫
            (Y.map u.toLoc).toFunctor.map
              ((p.app ⟨W⟩).toFunctor.map
                ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩).iso.hom) ≫
            ((b ≫ p).naturality u.toLoc).inv.toNatTrans.app
              ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩).snd
        rw [hap_nat_hom, hbp_nat_inv]
        have hp_nat := (p.naturality u.toLoc).hom.toNatTrans.naturality
          ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩).iso.hom
        dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_map, Functor.comp_obj] at hp_nat
        have hinv : (p.naturality u.toLoc).hom.toNatTrans.app
              ((b.app ⟨W⟩).toFunctor.obj ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩).snd) ≫
            (p.naturality u.toLoc).inv.toNatTrans.app
              ((b.app ⟨W⟩).toFunctor.obj ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩).snd) = 𝟙 _ :=
          Cat.Hom.hom_inv_id_toNatTrans_app (p.naturality u.toLoc) _
        have haux : ∀ {C : Type (u + 1)} [Category.{u} C] {o0 o1 o2 o3 o4 o5 : C}
            (f1 : o0 ⟶ o1) (f2 : o1 ⟶ o2) (f3 : o2 ⟶ o3) (g1 : o1 ⟶ o4) (g2 : o4 ⟶ o5)
            (h1 : o2 ⟶ o5) (h2 : o5 ⟶ o2),
            f2 ≫ h1 = g1 ≫ g2 → h1 ≫ h2 = 𝟙 o2 →
            f1 ≫ f2 ≫ f3 = (f1 ≫ g1) ≫ g2 ≫ h2 ≫ f3 := by
          intro C _ o0 o1 o2 o3 o4 o5 f1 f2 f3 g1 g2 h1 h2 hp hi
          calc f1 ≫ f2 ≫ f3 = f1 ≫ (f2 ≫ 𝟙 o2) ≫ f3 := by simp
            _ = f1 ≫ (f2 ≫ h1 ≫ h2) ≫ f3 := by rw [hi]
            _ = f1 ≫ ((f2 ≫ h1) ≫ h2) ≫ f3 := by simp only [Category.assoc]
            _ = f1 ≫ ((g1 ≫ g2) ≫ h2) ≫ f3 := by rw [hp]
            _ = (f1 ≫ g1) ≫ g2 ≫ h2 ≫ f3 := by simp only [Category.assoc]
        rw [Functor.map_comp, Functor.map_comp]
        exact haux _ _ _ _ _ _ _ hp_nat hinv }
  have hm₀_eq : m₀ ≫ U.toSource = m₀ ≫ U.toBase := by
    ext W x
    change ((U.equiv W).obj ⟨⟨spaceRep_preimage U W (mObj W x)⟩⟩).fst.down.as =
      ((U.equiv W).obj ⟨⟨spaceRep_preimage U W (mObj W x)⟩⟩).snd.down.as
    rw [spaceRep_equiv_preimage]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (equalizer.condition S.toSource S.toBase) W) x
  let m : S.isomSpace ⟶ U.isomSpace := equalizer.lift m₀ hm₀_eq
  have hm_ι : m ≫ equalizer.ι U.toSource U.toBase = m₀ := equalizer.lift_ι m₀ hm₀_eq
  have hm_eq : ∀ (W : Scheme.{u}ᵒᵖ) (x : S.isomSpace.obj W),
      let source := (S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩
      (U.equiv W).obj ⟨⟨(equalizer.ι U.toSource U.toBase).app W (m.app W x)⟩⟩ =
        ⟨source.fst, source.snd, (p.app ⟨W⟩).toFunctor.mapIso source.iso⟩ := fun W x => by
    have h1 : (equalizer.ι U.toSource U.toBase).app W (m.app W x) = m₀.app W x :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hm_ι W) x
    rw [h1]
    exact spaceRep_equiv_preimage U W (mObj W x)
  have hm_base : m ≫ U.isomToBase = S.isomToBase := by
    ext W x
    change ((U.equiv W).obj ⟨⟨(equalizer.ι U.toSource U.toBase).app W (m.app W x)⟩⟩).snd.down.as =
      ((S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W x⟩⟩).snd.down.as
    rw [hm_eq W x]
  -- Step 2: Build `s : yoneda.obj T ⟶ U.isomSpace`.
  let sObj : ∀ (W : Scheme.{u}ᵒᵖ) (g : W.unop ⟶ T),
      CategoricalPullback ((a ≫ p).app ⟨W⟩).toFunctor ((b ≫ p).app ⟨W⟩).toFunctor :=
    fun W g =>
      ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, ((t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩).iso⟩
  let s₀ : yoneda.obj T ⟶ U.space :=
    { app := fun W => TypeCat.ofHom fun g => spaceRep_preimage U W (sObj W g)
      naturality := fun W W' u => by
        ext g
        apply spaceRep_obj_injective U W'
        change (U.equiv W').obj ⟨⟨spaceRep_preimage U W' (sObj W' (u.unop ≫ g))⟩⟩ =
          (U.equiv W').obj ⟨⟨U.space.map u (spaceRep_preimage U W (sObj W g))⟩⟩
        rw [spaceRep_equiv_preimage, spaceRep_map_equiv, spaceRep_equiv_preimage]
        dsimp only [sObj, TauCeti.Stack.twoFiberProduct.map]
        congr 1
        ext
        simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom]
        erw [hap_nat_hom, hbp_nat_inv, ha_nat_hom, hb_nat_inv]
        have htw := ((t.naturality u.toLoc).hom.toNatTrans.app
          (show (schemeStack T).toSchPseudofunctor.obj ⟨W⟩ from ⟨⟨g⟩⟩)).w
        dsimp only [Cat.Hom.comp_toFunctor, Functor.comp_obj,
          TauCeti.Stack.twoFiberProduct.map, TauCeti.Stack.twoFiberProduct.mapIso_hom] at htw
        have hinv_snd : ((t.naturality u.toLoc).hom.toNatTrans.app
              (show (schemeStack T).toSchPseudofunctor.obj ⟨W⟩ from ⟨⟨g⟩⟩)).snd ≫
            ((t.naturality u.toLoc).inv.toNatTrans.app
              (show (schemeStack T).toSchPseudofunctor.obj ⟨W⟩ from ⟨⟨g⟩⟩)).snd = 𝟙 _ := by
          have := congrArg CategoricalPullback.Hom.snd
            (Cat.Hom.hom_inv_id_toNatTrans_app (t.naturality u.toLoc)
              (show (schemeStack T).toSchPseudofunctor.obj ⟨W⟩ from ⟨⟨g⟩⟩))
          exact this
        have hcancel : (p.app ⟨W'⟩).toFunctor.map
              (((t.naturality u.toLoc).hom.toNatTrans.app
                (show (schemeStack T).toSchPseudofunctor.obj ⟨W⟩ from ⟨⟨g⟩⟩)).snd) ≫
            (p.app ⟨W'⟩).toFunctor.map
              (((t.naturality u.toLoc).inv.toNatTrans.app
                (show (schemeStack T).toSchPseudofunctor.obj ⟨W⟩ from ⟨⟨g⟩⟩)).snd) = 𝟙 _ := by
          rw [← Functor.map_comp, hinv_snd, CategoryTheory.Functor.map_id]
        have haux : ∀ {C : Type (u + 1)} [Category.{u} C] {o0 o1 o2 o3 o4 o5 : C}
            (f1 : o0 ⟶ o1) (f2 : o1 ⟶ o2) (f3 : o2 ⟶ o3) (f4 : o3 ⟶ o4)
            (g0 : o0 ⟶ o5) (g1 : o5 ⟶ o4) (g2 : o4 ⟶ o5),
            f1 ≫ (f2 ≫ f3 ≫ f4) = g0 ≫ g1 → g1 ≫ g2 = 𝟙 o5 →
            g0 = (f1 ≫ f2) ≫ f3 ≫ f4 ≫ g2 := by
          intro C _ o0 o1 o2 o3 o4 o5 f1 f2 f3 f4 g0 g1 g2 hw hc
          calc g0 = g0 ≫ 𝟙 o5 := (Category.comp_id _).symm
            _ = g0 ≫ (g1 ≫ g2) := by rw [hc]
            _ = (g0 ≫ g1) ≫ g2 := (Category.assoc _ _ _).symm
            _ = (f1 ≫ (f2 ≫ f3 ≫ f4)) ≫ g2 := by rw [hw]
            _ = (f1 ≫ f2) ≫ f3 ≫ f4 ≫ g2 := by simp only [Category.assoc]
        exact haux _ _ _ _ _ _ _ htw hcancel }
  have hs₀_eq : s₀ ≫ U.toSource = s₀ ≫ U.toBase := by
    ext W g
    change ((U.equiv W).obj ⟨⟨spaceRep_preimage U W (sObj W g)⟩⟩).fst.down.as =
      ((U.equiv W).obj ⟨⟨spaceRep_preimage U W (sObj W g)⟩⟩).snd.down.as
    rw [spaceRep_equiv_preimage]
  let s : yoneda.obj T ⟶ U.isomSpace := equalizer.lift s₀ hs₀_eq
  have hs_ι : s ≫ equalizer.ι U.toSource U.toBase = s₀ := equalizer.lift_ι s₀ hs₀_eq
  have hs_eq : ∀ (W : Scheme.{u}ᵒᵖ) (g : W.unop ⟶ T),
      let test := (t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩
      (U.equiv W).obj ⟨⟨(equalizer.ι U.toSource U.toBase).app W (s.app W g)⟩⟩ =
        ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, test.iso⟩ := fun W g => by
    have h1 : (equalizer.ι U.toSource U.toBase).app W (s.app W g) = s₀.app W g :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hs_ι W) g
    rw [h1]
    exact spaceRep_equiv_preimage U W (sObj W g)
  have hs_base : s ≫ U.isomToBase = 𝟙 _ := by
    ext W g
    change ((U.equiv W).obj ⟨⟨(equalizer.ι U.toSource U.toBase).app W (s.app W g)⟩⟩).snd.down.as = g
    rw [hs_eq W g]
  -- Step 3: Build `R : SpaceRep δ t` with `R.space := pullback m s`, `i := pullback.fst m s`.
  let P : SchemePresheaf.{u} := pullback m s
  let i : P ⟶ S.isomSpace := pullback.fst m s
  let qT : P ⟶ yoneda.obj T := pullback.snd m s
  have hS_alg : IsAlgebraicSpace S.isomSpace := relativeDiagonalTest_isomSpace_algebraic S
  have hU_alg : IsAlgebraicSpace U.isomSpace := relativeDiagonalTest_isomSpace_algebraic U
  have hP_alg : IsAlgebraicSpace P := isAlgebraicSpace_pullback m s hS_alg (IsAlgebraicSpace.yoneda_obj T) hU_alg
  have hi_base : i ≫ S.isomToBase = qT := by
    calc i ≫ S.isomToBase = i ≫ m ≫ U.isomToBase := by rw [hm_base]
      _ = (i ≫ m) ≫ U.isomToBase := (Category.assoc _ _ _).symm
      _ = (qT ≫ s) ≫ U.isomToBase := by rw [pullback.condition]
      _ = qT ≫ (s ≫ U.isomToBase) := Category.assoc _ _ _
      _ = qT := by rw [hs_base, Category.comp_id]
  have : Mono s := mono_of_mono_fac hs_base
  have hi_inj (W : Scheme.{u}ᵒᵖ) : Function.Injective (i.app W) := by
    have hi : Mono i := inferInstanceAs (Mono (pullback.fst m s))
    intro x y hxy
    apply yonedaEquiv.symm.injective
    apply (cancel_mono i).mp
    apply yonedaEquiv.injective
    change i.app W ((yonedaEquiv.symm x).app W (𝟙 W.unop)) =
      i.app W ((yonedaEquiv.symm y).app W (𝟙 W.unop))
    simpa [yonedaEquiv] using hxy
  have hcomp (W : Scheme.{u}ᵒᵖ) (z : P.obj W) :
      let source := (S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W (i.app W z)⟩⟩
      let g : W.unop ⟶ T := qT.app W z
      (⟨source.fst, source.snd, (p.app ⟨W⟩).toFunctor.mapIso source.iso⟩ :
        CategoricalPullback ((a ≫ p).app ⟨W⟩).toFunctor ((b ≫ p).app ⟨W⟩).toFunctor) =
        ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, ((t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩).iso⟩ := by
    dsimp only
    rw [← hm_eq W (i.app W z), ← hs_eq W (qT.app W z)]
    have hms : m.app W (i.app W z) = s.app W (qT.app W z) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := m) (g := s)) W) z
    rw [hms]
  have hLift (W : Scheme.{u}ᵒᵖ) (g : W.unop ⟶ T)
      (τ : (a.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩ ≅ (b.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩)
      (xS : S.isomSpace.obj W)
      (hx : (S.equiv W).obj ⟨⟨(equalizer.ι S.toSource S.toBase).app W xS⟩⟩ =
        ⟨⟨⟨g⟩⟩, ⟨⟨g⟩⟩, τ⟩)
      (hτ : (p.app ⟨W⟩).toFunctor.map τ.hom = ((t.app ⟨W⟩).toFunctor.obj ⟨⟨g⟩⟩).iso.hom) :
      ∃ z : P.obj W, i.app W z = xS := by
    have hms_eq : m.app W xS = s.app W g := by
      have hι_inj : ∀ {u₁ u₂ : U.isomSpace.obj W},
          (equalizer.ι U.toSource U.toBase).app W u₁ =
            (equalizer.ι U.toSource U.toBase).app W u₂ → u₁ = u₂ := by
        intro u₁ u₂ hu
        have hhom : yonedaEquiv.symm u₁ ≫ equalizer.ι U.toSource U.toBase =
            yonedaEquiv.symm u₂ ≫ equalizer.ι U.toSource U.toBase := by
          apply yonedaEquiv.injective
          change (equalizer.ι U.toSource U.toBase).app W ((yonedaEquiv.symm u₁).app W (𝟙 W.unop)) =
            (equalizer.ι U.toSource U.toBase).app W ((yonedaEquiv.symm u₂).app W (𝟙 W.unop))
          have h1 : (yonedaEquiv.symm u₁).app W (𝟙 W.unop) = u₁ := by simp [yonedaEquiv]
          have h2 : (yonedaEquiv.symm u₂).app W (𝟙 W.unop) = u₂ := by simp [yonedaEquiv]
          rw [h1, h2]; exact hu
        exact yonedaEquiv.symm.injective (cancel_mono (equalizer.ι U.toSource U.toBase) |>.mp hhom)
      apply hι_inj
      apply spaceRep_obj_injective U W
      rw [hm_eq W xS, hs_eq W g, hx]
      congr 1
      ext
      exact hτ
    let z_hom : yoneda.obj W.unop ⟶ P :=
      pullback.lift (yonedaEquiv.symm xS) (yoneda.map g) (by
        apply yonedaEquiv.injective
        change m.app W ((yonedaEquiv.symm xS).app W (𝟙 W.unop)) = s.app W (𝟙 W.unop ≫ g)
        have h1 : (yonedaEquiv.symm xS).app W (𝟙 W.unop) = xS := by simp [yonedaEquiv]
        rw [h1, Category.id_comp]
        exact hms_eq)
    let z : P.obj W := z_hom.app W (𝟙 W.unop)
    have hz_i : i.app W z = xS := by
      change (z_hom ≫ i).app W (𝟙 W.unop) = xS
      dsimp only [z_hom, i]
      rw [pullback.lift_fst]
      simp [yonedaEquiv]
    exact ⟨z, hz_i⟩
  obtain ⟨⟨rspace, halg, equiv, hequiv, hnat⟩, hspace, hbase⟩ :=
    relativeDiagonalTest_of_isomSubspace p δ eA eB hcompat T t S P i qT
      hP_alg hi_base hi_inj hcomp hLift
  dsimp only at hspace
  subst rspace
  simp only [eqToHom_refl, Category.id_comp] at hbase
  refine ⟨m, s, ⟨P, halg, equiv, hequiv, hnat⟩, i, hm_base, hs_base, hm_eq, hs_eq, ?_⟩
  rw [← hbase]
  exact IsPullback.of_hasPullback m s

end HodgeAtoms.Stack
