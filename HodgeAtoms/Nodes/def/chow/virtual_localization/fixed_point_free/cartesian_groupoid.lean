module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.represented_isos
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open StacksBridge

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- In a 2-Cartesian square of schemes over a stack `Q`, maps to the upper-left
scheme are the same as isomorphisms in `Q` between the images of the two
projections: such an isomorphism determines a unique map, compatibly with
restriction. -/
theorem exists_arrow_parametrization {U R : AlgebraicGeometry.Scheme.{u}} (s t : R ⟶ U) {Q : StackInGroupoids.{u}}
    (c : StackInGroupoids.Hom (schemeStack U) Q)
    (sq : IsTwoCartesian (schemeStackMap s) (schemeStackMap t) c c) :
    let B := fun (W : AlgebraicGeometry.Scheme.{u}) (x : W ⟶ U) => (c.app ⟨Opposite.op W⟩).toFunctor.obj (mapObj x)
    ∃ r : ∀ {W : AlgebraicGeometry.Scheme.{u}} {x y : W ⟶ U}, (B W x ≅ B W y) → (W ⟶ R),
      (∀ {W : AlgebraicGeometry.Scheme.{u}} {x y : W ⟶ U} (e : B W x ≅ B W y), r e ≫ s = x ∧ r e ≫ t = y) ∧
      (∀ {W : AlgebraicGeometry.Scheme.{u}} {x y : W ⟶ U}, Function.Injective (r (x := x) (y := y))) ∧
      (∀ {W : AlgebraicGeometry.Scheme.{u}} (a : W ⟶ R) {x y : W ⟶ U}, a ≫ s = x → a ≫ t = y →
        ∃ e : B W x ≅ B W y, r e = a) ∧
      ∀ {W W' : AlgebraicGeometry.Scheme.{u}} (f : W' ⟶ W) {x y : W ⟶ U} (e : B W x ≅ B W y),
        f ≫ r e = r (x := f ≫ x) (y := f ≫ y) (transpIso (α := c) (β := c) f e) := by
  intro B
  obtain ⟨cell, hcell⟩ := sq.exists_lift_isEquivalence
  let L := fun W : AlgebraicGeometry.Scheme.{u} =>
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} c c (schemeStackMap s) (schemeStackMap t)
      cell).app ⟨Opposite.op W⟩).toFunctor
  let m : ∀ {W : AlgebraicGeometry.Scheme.{u}} {x y : W ⟶ U}, (B W x ≅ B W y) →
      Limits.CategoricalPullback (c.app ⟨Opposite.op W⟩).toFunctor (c.app ⟨Opposite.op W⟩).toFunctor :=
    fun e => ⟨mapObj _, mapObj _, e⟩
  let yobj : ∀ {W : AlgebraicGeometry.Scheme.{u}} {x y : W ⟶ U}, (B W x ≅ B W y) →
      (schemeStack R).toSchPseudofunctor.obj ⟨Opposite.op W⟩ :=
    fun {W x y} e => letI := hcell (Opposite.op W); (L W).objPreimage (m (x := x) (y := y) e)
  let isoE : ∀ {W : AlgebraicGeometry.Scheme.{u}} {x y : W ⟶ U} (e : B W x ≅ B W y),
      (L W).obj (yobj e) ≅ m e :=
    fun {W x y} e => letI := hcell (Opposite.op W);
      (L W).objObjPreimageIso (m (x := x) (y := y) e)
  let r : ∀ {W : AlgebraicGeometry.Scheme.{u}} {x y : W ⟶ U}, (B W x ≅ B W y) → (W ⟶ R) :=
    fun e => (yobj e).down.as
  have hmapObjDown : ∀ {T W : AlgebraicGeometry.Scheme.{u}} (p : W ⟶ T), (mapObj p).down.as = p := by
    intro T W p
    rw [StacksBridge.mapObj_eq]
  have heqFibre : ∀ {T : AlgebraicGeometry.Scheme.{u}} {d : AlgebraicGeometry.Scheme.{u}ᵒᵖ}
      {p q : (schemeStack T).toSchPseudofunctor.obj ⟨d⟩}, (p ⟶ q) → p = q := by
    intro T d p q m
    apply ULift.ext
    apply Discrete.ext
    exact Discrete.eq_of_hom m
  have hsub : ∀ {T : AlgebraicGeometry.Scheme.{u}} (b : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ)
      {u v : (schemeStack T).toSchPseudofunctor.obj b} (p q : u ⟶ v), p = q := by
    intro T b u v p q
    rcases p with ⟨p⟩
    rcases q with ⟨q⟩
    exact congrArg _ (Subsingleton.elim p q)
  have hσmap : ∀ {A B W : AlgebraicGeometry.Scheme.{u}} (φ : A ⟶ B) (p : W ⟶ A),
      ((schemeStackMap φ).app ⟨Opposite.op W⟩).toFunctor.obj (mapObj p) = mapObj (p ≫ φ) := by
    intro A B W φ p
    apply ULift.ext
    apply Discrete.ext
    simp only [StacksBridge.mapObj_eq]
    change (yoneda.map φ).app (Opposite.op W) p = p ≫ φ
    rfl
  have hyobj : ∀ {W : AlgebraicGeometry.Scheme.{u}} {x y : W ⟶ U} (e : B W x ≅ B W y),
      yobj e = mapObj (r e) := by
    intro W x y e
    apply ULift.ext
    apply Discrete.ext
    rw [hmapObjDown]
  have hfst : ∀ {W : AlgebraicGeometry.Scheme.{u}} {x y : W ⟶ U} (e : B W x ≅ B W y),
      ((schemeStackMap s).app ⟨Opposite.op W⟩).toFunctor.obj (yobj e) = mapObj x := by
    intro W x y e
    exact heqFibre
      ((Limits.CategoricalPullback.π₁ (c.app ⟨Opposite.op W⟩).toFunctor
        (c.app ⟨Opposite.op W⟩).toFunctor).mapIso (isoE e)).hom
  have hsnd : ∀ {W : AlgebraicGeometry.Scheme.{u}} {x y : W ⟶ U} (e : B W x ≅ B W y),
      ((schemeStackMap t).app ⟨Opposite.op W⟩).toFunctor.obj (yobj e) = mapObj y := by
    intro W x y e
    exact heqFibre
      ((Limits.CategoricalPullback.π₂ (c.app ⟨Opposite.op W⟩).toFunctor
        (c.app ⟨Opposite.op W⟩).toFunctor).mapIso (isoE e)).hom
  have hs : ∀ {W : AlgebraicGeometry.Scheme.{u}} {x y : W ⟶ U} (e : B W x ≅ B W y),
      r e ≫ s = x ∧ r e ≫ t = y := by
    intro W x y e
    constructor
    · have h₁ : ((schemeStackMap s).app ⟨Opposite.op W⟩).toFunctor.obj (mapObj (r e)) =
          mapObj x := by
        rw [← hyobj e]
        exact hfst e
      rw [hσmap] at h₁
      have h := congrArg (fun o => o.down.as) h₁
      rw [hmapObjDown, hmapObjDown] at h
      exact h
    · have h₁ : ((schemeStackMap t).app ⟨Opposite.op W⟩).toFunctor.obj (mapObj (r e)) =
          mapObj y := by
        rw [← hyobj e]
        exact hsnd e
      rw [hσmap] at h₁
      have h := congrArg (fun o => o.down.as) h₁
      rw [hmapObjDown, hmapObjDown] at h
      exact h
  have hinj : ∀ {W : AlgebraicGeometry.Scheme.{u}} {x y : W ⟶ U}, Function.Injective (r (x := x) (y := y)) := by
    intro W x y e₁ e₂ h
    have hy : yobj e₁ = yobj e₂ := by rw [hyobj e₁, hyobj e₂, h]
    have i : m e₁ ≅ m e₂ :=
      (isoE e₁).symm ≪≫ eqToIso (congrArg (L W).obj hy) ≪≫ isoE e₂
    have hf : i.hom.fst = 𝟙 _ := hsub _ _ _
    have hs₂ : i.hom.snd = 𝟙 _ := hsub _ _ _
    have hw := i.hom.w
    apply Iso.ext
    simpa [hf, hs₂] using hw.symm
  have hex : ∀ {W : AlgebraicGeometry.Scheme.{u}} (a : W ⟶ R) {x y : W ⟶ U}, a ≫ s = x → a ≫ t = y →
      ∃ e : B W x ≅ B W y, r e = a := by
    intro W a x y hx hy
    have hσa : ((schemeStackMap s).app ⟨Opposite.op W⟩).toFunctor.obj (mapObj a) = mapObj x := by
      rw [hσmap, hx]
    have hτa : ((schemeStackMap t).app ⟨Opposite.op W⟩).toFunctor.obj (mapObj a) = mapObj y := by
      rw [hσmap, hy]
    let γ := ((L W).obj (mapObj a)).iso
    let e : B W x ≅ B W y :=
      ((c.app ⟨Opposite.op W⟩).toFunctor.mapIso (eqToIso hσa)).symm ≪≫ γ ≪≫
        (c.app ⟨Opposite.op W⟩).toFunctor.mapIso (eqToIso hτa)
    refine ⟨e, ?_⟩
    have isoA : (L W).obj (mapObj a) ≅ m e := by
      refine Limits.CategoricalPullback.mkIso (eqToIso hσa) (eqToIso hτa) ?_
      have he : e.hom = (c.app ⟨Opposite.op W⟩).toFunctor.map (eqToHom hσa.symm) ≫ γ.hom ≫
          (c.app ⟨Opposite.op W⟩).toFunctor.map (eqToHom hτa) := rfl
      have hcancel : (eqToIso hσa).hom ≫ eqToHom hσa.symm = 𝟙 _ := (eqToIso hσa).hom_inv_id
      rw [he]
      simp only [← Category.assoc, ← Functor.map_comp]
      show (c.app ⟨Opposite.op W⟩).toFunctor.map ((eqToIso hσa).hom ≫ eqToHom hσa.symm) ≫
          γ.hom ≫ (c.app ⟨Opposite.op W⟩).toFunctor.map (eqToHom hτa) =
        ((L W).obj (mapObj a)).iso.hom ≫
          (c.app ⟨Opposite.op W⟩).toFunctor.map (eqToIso hτa).hom
      rw [hcancel, CategoryTheory.Functor.map_id, Category.id_comp] <;> rfl
    haveI := hcell (Opposite.op W)
    have isoY : (L W).obj (yobj e) ≅ (L W).obj (mapObj a) := isoE e ≪≫ isoA.symm
    have hy₂ : yobj e = mapObj a :=
      heqFibre ((L W).preimageIso isoY).hom
    have hdown := congrArg (fun o => o.down.as) hy₂
    rw [hmapObjDown] at hdown
    exact hdown
  have hnat : ∀ {W W' : AlgebraicGeometry.Scheme.{u}} (f : W' ⟶ W) {x y : W ⟶ U} (e : B W x ≅ B W y),
      f ≫ r e = r (x := f ≫ x) (y := f ≫ y) (transpIso (α := c) (β := c) f e) := by
    intro W W' f x y e
    let P := TauCeti.Stack.twoFiberProduct.map.{u + 1, u, u, u + 1} c c f.op
    let pull : (schemeStack R).toSchPseudofunctor.obj ⟨Opposite.op W'⟩ :=
      ((schemeStack R).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (yobj e)
    have isoL : (L W').obj pull ≅ P.obj ((L W).obj (yobj e)) :=
      (TauCeti.Stack.twoFiberProduct.liftNaturality.{u + 1, u, u, u + 1} c c
        (schemeStackMap s) (schemeStackMap t) cell f.op.toLoc).app (yobj e)
    have iso_m : P.obj (m e) ≅ m (transpIso (α := c) (β := c) f e) := by
      have hf1 : ((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (mapObj x) = mapObj (f ≫ x) :=
        schemeStack_map_toLoc_mapObj f.op x
      have hf2 : ((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (mapObj y) = mapObj (f ≫ y) :=
        schemeStack_map_toLoc_mapObj f.op y
      refine Limits.CategoricalPullback.mkIso (eqToIso hf1) (eqToIso hf2) ?_
      show (c.app ⟨Opposite.op W'⟩).toFunctor.map (eqToHom hf1) ≫
          (transpIso (α := c) (β := c) f e).hom =
        (TauCeti.Stack.twoFiberProduct.mapIso c c f.op (m e)).hom ≫
          (c.app ⟨Opposite.op W'⟩).toFunctor.map (eqToHom hf2)
      simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom, transpIso_eq, appCompIso_hom,
        appCompIso_inv, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, ← Functor.map_comp,
        eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.assoc,
        Category.id_comp, Category.comp_id]
      simp only [m]
      have hpair1 : (c.app ⟨Opposite.op W'⟩).toFunctor.map (eqToHom hf1) ≫
          eqToHom (congrArg (c.app ⟨Opposite.op W'⟩).toFunctor.obj
            (schemeStack_map_toLoc_mapObj f.op x)).symm = 𝟙 _ := by
        rw [show (congrArg (c.app ⟨Opposite.op W'⟩).toFunctor.obj
              (schemeStack_map_toLoc_mapObj f.op x)).symm =
            congrArg (c.app ⟨Opposite.op W'⟩).toFunctor.obj
              (schemeStack_map_toLoc_mapObj f.op x).symm from rfl,
          ← CategoryTheory.eqToHom_map, ← CategoryTheory.Functor.map_comp, eqToHom_trans,
          show eqToHom (hf1.trans (schemeStack_map_toLoc_mapObj f.op x).symm) = 𝟙 _ from rfl,
          CategoryTheory.Functor.map_id]
        exact hf1.symm
      have hpair2 : eqToHom ((congrArg
            (fun F : (schemeStack U).toSchPseudofunctor.obj ⟨Opposite.op W⟩ ⥤
              Q.toSchPseudofunctor.obj ⟨Opposite.op W'⟩ => F.obj (mapObj y))
            (CategoryTheory.Cat.Hom.comp_toFunctor _ _)).trans
          ((CategoryTheory.Functor.comp_obj _ _ _).trans
            (congrArg (c.app ⟨Opposite.op W'⟩).toFunctor.obj
              (schemeStack_map_toLoc_mapObj f.op y)))) =
          (c.app ⟨Opposite.op W'⟩).toFunctor.map (eqToHom hf2) := by
        rw [CategoryTheory.eqToHom_map] <;> rfl
      rw [← Category.assoc]
      exact (congrArg (· ≫ _) hpair1).trans ((Category.id_comp _).trans
        (congrArg (fun g => (c.naturality f.op.toLoc).hom.toNatTrans.app (mapObj x) ≫
          (Q.toSchPseudofunctor.map f.op.toLoc).toFunctor.map e.hom ≫
          (c.naturality f.op.toLoc).inv.toNatTrans.app (mapObj y) ≫ g) hpair2))
    have isoChain : (L W').obj pull ≅ m (transpIso (α := c) (β := c) f e) :=
      isoL ≪≫ P.mapIso (isoE e) ≪≫ iso_m
    haveI := hcell (Opposite.op W')
    have isoY : (L W').obj pull ≅ (L W').obj (yobj (transpIso (α := c) (β := c) f e)) :=
      isoChain ≪≫ (isoE _).symm
    have hy₂ : pull = yobj (transpIso (α := c) (β := c) f e) :=
      heqFibre ((L W').preimageIso isoY).hom
    have hpt : mapObj (f ≫ r e) =
        mapObj (r (transpIso (α := c) (β := c) f e)) := by
      show mapObj (f.op.unop ≫ r e) = _
      rw [← schemeStack_map_toLoc_mapObj f.op (r e), ← hyobj e]
      exact hy₂.trans (hyobj _)
    have hdown := congrArg (fun o => o.down.as) hpt
    rw [hmapObjDown, hmapObjDown] at hdown
    exact hdown
  refine ⟨r, hs, ?_, hex, hnat⟩
  intro W x y a₁ a₂ h
  exact hinj h

/-- A 2-Cartesian square of schemes over a stack, with the schemes over a base
`S`, is the arrow square of a groupoid scheme over `S`: the given schemes of
objects and arrows carry composition, unit and inverse. -/
theorem exists_groupoidScheme_of_isTwoCartesian {S : AlgebraicGeometry.Scheme.{u}} {U R : Over S} (s t : R ⟶ U)
    {Q : StackInGroupoids.{u}} (c : StackInGroupoids.Hom (schemeStack U.left) Q)
    (sq : IsTwoCartesian (schemeStackMap s.left) (schemeStackMap t.left) c c) :
    ∃ G : Stacks.Groupoids.GroupoidScheme S, ∃ (ho : G.objects = U) (ha : G.arrows = R),
      G.source ≫ eqToHom ho = eqToHom ha ≫ s ∧ G.target ≫ eqToHom ho = eqToHom ha ≫ t := by
  obtain ⟨r, hr, hinj, hex, hnat⟩ := exists_arrow_parametrization s.left t.left c sq
  let B' : ∀ W : Over S, (W ⟶ U) → Q.toSchPseudofunctor.obj ⟨Opposite.op W.left⟩ :=
    fun W x => (c.app ⟨Opposite.op W.left⟩).toFunctor.obj (mapObj x.left)
  let r' : ∀ {W : Over S} {x y : W ⟶ U}, (B' W x ≅ B' W y) → (W ⟶ R) :=
    fun {W x y} e => Over.homMk (r e) (by
      rw [← Over.w s, ← Category.assoc, (hr e).1, Over.w])
  have hs' : ∀ {W : Over S} {x y : W ⟶ U} (e : B' W x ≅ B' W y), r' e ≫ s = x := by
    intro W x y e
    apply Over.OverMorphism.ext
    exact (hr e).1
  have ht' : ∀ {W : Over S} {x y : W ⟶ U} (e : B' W x ≅ B' W y), r' e ≫ t = y := by
    intro W x y e
    apply Over.OverMorphism.ext
    exact (hr e).2
  have hinj' : ∀ {W : Over S} {x y : W ⟶ U}, Function.Injective (r' (x := x) (y := y)) := by
    intro W x y e₁ e₂ h
    exact hinj (congrArg Over.Hom.left h)
  have hex' : ∀ {W : Over S} (a : W ⟶ R) {x y : W ⟶ U}, a ≫ s = x → a ≫ t = y →
      ∃ e : B' W x ≅ B' W y, r' e = a := by
    intro W a x y hx hy
    have hx' : a.left ≫ s.left = x.left := by rw [← Over.comp_left, hx]
    have hy' : a.left ≫ t.left = y.left := by rw [← Over.comp_left, hy]
    obtain ⟨e, he⟩ := hex a.left hx' hy'
    refine ⟨e, ?_⟩
    apply Over.OverMorphism.ext
    exact he
  let P : ∀ {W V : Over S}, (V ⟶ W) → Q.toSchPseudofunctor.obj ⟨Opposite.op W.left⟩ ⥤
      Q.toSchPseudofunctor.obj ⟨Opposite.op V.left⟩ :=
    fun {W V} f => (Q.toSchPseudofunctor.map f.left.op.toLoc).toFunctor
  let b : ∀ {W V : Over S} (f : V ⟶ W) (x : W ⟶ U) (x' : V ⟶ U) (_ : f ≫ x = x'),
      (P f).obj (B' W x) ≅ B' V x' :=
    fun {W V} f x x' h => (appCompIso c f.left x.left).symm ≪≫
      eqToIso (congrArg (fun z : V.left ⟶ U.left =>
        (c.app ⟨Opposite.op V.left⟩).toFunctor.obj (mapObj z)) (by
        rw [← Over.comp_left, h]))
  have hn : ∀ {W V : Over S} (f : V ⟶ W) {x y : W ⟶ U} (e : B' W x ≅ B' W y)
      {x' y' : V ⟶ U} (hx : f ≫ x = x') (hy : f ≫ y = y'),
      f ≫ r' e = r' ((b f x x' hx).symm ≪≫ (P f).mapIso e ≪≫ b f y y' hy) := by
    intro W V f x y e x' y' hx hy
    subst x' y'
    apply Over.OverMorphism.ext
    refine (hnat f.left e).trans ?_
    apply congrArg r
    simp only [b, P, transpIso_eq, eqToIso_refl, Iso.trans_refl, Iso.symm_symm_eq]
  refine exists_groupoidScheme_of_represented_isos (S := S)
    (D := fun W : Over S => Q.toSchPseudofunctor.obj ⟨Opposite.op W.left⟩)
    s t B' r' hs' ht' (fun {W x y} a₁ a₂ h => hinj' h) hex' P b hn

end HodgeAtoms.Stack
