module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm.isom_transfer
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm.point_app
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_base_change
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_comp_iso_of_point_iso
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # After a cover, isomorphisms in the mixed quotient are isomorphisms in `[X/G]` -/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

open StacksBridge

attribute [local instance] CategoryTheory.uliftCategory

/-- The components of isomorphic transformations are isomorphic. -/
private theorem nonempty_app_iso_of_iso {F G : SchPseudofunctor.{u}} {s t : F ⟶ G} (i : s ≅ t)
    (U : Scheme.{u}ᵒᵖ) (k : F.obj ⟨U⟩) :
    Nonempty ((s.app ⟨U⟩).toFunctor.obj k ≅ (t.app ⟨U⟩).toFunctor.obj k) :=
  ⟨{ hom := (i.hom.as.app ⟨U⟩).toNatTrans.app k
     inv := (i.inv.as.app ⟨U⟩).toNatTrans.app k
     hom_inv_id := congrArg (fun m => (m.as.app ⟨U⟩).toNatTrans.app k) i.hom_inv_id
     inv_hom_id := congrArg (fun m => (m.as.app ⟨U⟩).toNatTrans.app k) i.inv_hom_id }⟩

/-- Isomorphic points of the stack of a scheme are equal. -/
private theorem point_eq_of_iso {Y T : Scheme.{u}}
    {x y : ULift.{u + 1} (Discrete (T ⟶ Y))} (h : Nonempty (x ≅ y)) : x.down.as = y.down.as := by
  obtain ⟨e⟩ := h
  exact Discrete.eq_of_hom e.hom

/-- In a categorical pullback over a thin base with thin second factor, the first projection is
bijective on isomorphisms between objects whose second components are isomorphic. -/
private theorem bijective_mapIso_fst {C₁ C₂ C : Type*} [Category C₁] [Category C₂] [Category C]
    (F : C₁ ⥤ C) (G : C₂ ⥤ C) [∀ x y : C₂, Subsingleton (x ⟶ y)]
    [∀ x y : C, Subsingleton (x ⟶ y)] (X Y : CategoricalPullback F G)
    (h : Nonempty (X.snd ≅ Y.snd)) :
    Function.Bijective (fun i : X ≅ Y => (CategoricalPullback.π₁ F G).mapIso i) := by
  constructor
  · intro i j hij
    apply Iso.ext
    apply CategoricalPullback.hom_ext
    · exact congrArg Iso.hom hij
    · exact Subsingleton.elim _ _
  · intro α
    obtain ⟨β⟩ := h
    refine ⟨CategoricalPullback.mkIso α β (Subsingleton.elim _ _), ?_⟩
    apply Iso.ext
    rfl

/-- A lift of `a` along `f : T' ⟶ T` to the fibre product with a scheme over the base. -/
private theorem exists_lift_over_point {M : SchPseudofunctor.{u}} {Y E T T' : Scheme.{u}}
    (mm : M ⟶ (schemeStack Y).toSchPseudofunctor) (π : E ⟶ Y)
    (a : (schemeStack T).toSchPseudofunctor ⟶ M) (f : T' ⟶ T) (ε : T' ⟶ E)
    (h : f ≫ (show ULift.{u + 1} (Discrete (T ⟶ Y)) from
        ((a.vcomp mm).app ⟨op T⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).down.as = ε ≫ π) :
    ∃ xt : (schemeStack T').toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} mm
        (schemeStackMap π : (schemeStack E).toSchPseudofunctor ⟶
          (schemeStack Y).toSchPseudofunctor),
      (∀ (U : Scheme.{u}ᵒᵖ) (o : (schemeStack T').toSchPseudofunctor.obj ⟨U⟩),
        Nonempty (((xt.app ⟨U⟩).toFunctor.obj o).snd ≅
          ((schemeStackMap ε).app ⟨U⟩).toFunctor.obj o)) ∧
      ∀ (U : Scheme.{u}ᵒᵖ) (o : (schemeStack T').toSchPseudofunctor.obj ⟨U⟩),
        Nonempty (((xt.app ⟨U⟩).toFunctor.obj o).fst ≅
          (a.app ⟨U⟩).toFunctor.obj (((schemeStackMap f).app ⟨U⟩).toFunctor.obj o)) := by
  let am : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor := a.vcomp mm
  have hpt := (schemeStack_hom_app_point am f).trans h
  obtain ⟨eIso, -⟩ := schemeStackMap_comp_iso_of_point_iso (V := schemeStack Y) am
    (schemeStackMap π) f ε
    (eqToIso (congrArg (fun g => (ULift.up (Discrete.mk g) :
      ULift.{u + 1} (Discrete (T' ⟶ Y)))) hpt))
  let F : (schemeStack T').toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor :=
    schemeStackMap f
  let E' : (schemeStack T').toSchPseudofunctor ⟶ (schemeStack E).toSchPseudofunctor :=
    schemeStackMap ε
  let P' : (schemeStack E).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor :=
    schemeStackMap π
  have eIso' : F ≫ am ≅ E' ≫ P' := eIso
  have cell : (F ≫ a) ≫ mm ≅ E' ≫ P' := Bicategory.associator F a mm ≪≫ eIso'
  refine ⟨TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} mm P' (F ≫ a) E' cell, ?_, ?_⟩
  · intro U o
    exact nonempty_app_iso_of_iso
      (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} mm P' (F ≫ a) E' cell) U o
  · intro U o
    exact nonempty_app_iso_of_iso
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} mm P' (F ≫ a) E' cell) U o

/-- The closed subscheme of the test scheme over which two objects of `M` have the same point of
the separated base, and the cover of it on which both lift to the fibre product with `E`: the
isomorphism space of `a` and `b` becomes the isomorphism space of the images of the lifts. -/
private theorem isom_cover_generic {M N : SchPseudofunctor.{u}} {Y E : Scheme.{u}}
    [Y.IsSeparated] (mm : M ⟶ (schemeStack Y).toSchPseudofunctor) (π : E ⟶ Y)
    [IsAffineHom π] [Flat π] [LocallyOfFinitePresentation π] [Surjective π]
    (G : TauCeti.Stack.twoFiberProduct.{u + 1, u} mm
      (schemeStackMap π : (schemeStack E).toSchPseudofunctor ⟶
        (schemeStack Y).toSchPseudofunctor) ⟶ N)
    (hG : ∀ (U : Scheme.{u}ᵒᵖ) (X X' : (TauCeti.Stack.twoFiberProduct.{u + 1, u} mm
        (schemeStackMap π : (schemeStack E).toSchPseudofunctor ⟶
          (schemeStack Y).toSchPseudofunctor)).obj ⟨U⟩), Nonempty (X.snd ≅ X'.snd) →
      Function.Bijective (fun i : X ≅ X' => (G.app ⟨U⟩).toFunctor.mapIso i))
    (hrep : ∀ (V : Scheme.{u}) (c d : (schemeStack V).toSchPseudofunctor ⟶ M),
      Nonempty (SpaceRep c d))
    {T : Scheme.{u}} (a b : (schemeStack T).toSchPseudofunctor ⟶ M) (R : SpaceRep a b) :
    ∃ (Z : Scheme.{u}) (z : Z ⟶ T) (q₀ : R.isomSpace ⟶ yoneda.obj Z)
      (T' : Scheme.{u}) (w : T' ⟶ Z) (ε : T' ⟶ E)
      (xt yt : (schemeStack T').toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} mm
        (schemeStackMap π : (schemeStack E).toSchPseudofunctor ⟶
          (schemeStack Y).toSchPseudofunctor)),
      IsClosedImmersion z ∧ q₀ ≫ yoneda.map z = R.isomToBase ∧ IsAffineHom w ∧ Flat w ∧
      LocallyOfFinitePresentation w ∧ Surjective w ∧
      (∀ (U : Scheme.{u}ᵒᵖ) (o : (schemeStack T').toSchPseudofunctor.obj ⟨U⟩),
        Nonempty (((xt.app ⟨U⟩).toFunctor.obj o).snd ≅
          ((schemeStackMap ε).app ⟨U⟩).toFunctor.obj o)) ∧
      (∀ (U : Scheme.{u}ᵒᵖ) (o : (schemeStack T').toSchPseudofunctor.obj ⟨U⟩),
        Nonempty (((yt.app ⟨U⟩).toFunctor.obj o).snd ≅
          ((schemeStackMap ε).app ⟨U⟩).toFunctor.obj o)) ∧
      (∀ (U : Scheme.{u}ᵒᵖ) (o : (schemeStack T').toSchPseudofunctor.obj ⟨U⟩),
        Nonempty (((xt.app ⟨U⟩).toFunctor.obj o).fst ≅
          (a.app ⟨U⟩).toFunctor.obj (((schemeStackMap (w ≫ z)).app ⟨U⟩).toFunctor.obj o))) ∧
      (∀ (U : Scheme.{u}ᵒᵖ) (o : (schemeStack T').toSchPseudofunctor.obj ⟨U⟩),
        Nonempty (((yt.app ⟨U⟩).toFunctor.obj o).fst ≅
          (b.app ⟨U⟩).toFunctor.obj (((schemeStackMap (w ≫ z)).app ⟨U⟩).toFunctor.obj o))) ∧
      ∀ R₁ : SpaceRep (xt.vcomp G) (yt.vcomp G),
        ∃ f : pullback q₀ (yoneda.map w) ≅ R₁.isomSpace,
          f.hom ≫ R₁.isomToBase = pullback.snd q₀ (yoneda.map w) := by
  let am : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor := a.vcomp mm
  let bm : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor := b.vcomp mm
  let βa : T ⟶ Y := (show ULift.{u + 1} (Discrete (T ⟶ Y)) from
    (am.app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).down.as
  let βb : T ⟶ Y := (show ULift.{u + 1} (Discrete (T ⟶ Y)) from
    (bm.app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)).down.as
  let z := equalizer.ι βa βb
  have hz : IsClosedImmersion z := by dsimp only [z]; infer_instance
  -- isomorphisms only exist over the equalizer
  have hfac : ∀ (U : Scheme.{u}ᵒᵖ) (s : R.isomSpace.obj U),
      (show U.unop ⟶ T from R.isomToBase.app U s) ≫ βa =
        (show U.unop ⟶ T from R.isomToBase.app U s) ≫ βb := by
    intro U s
    obtain ⟨ε, h1, -⟩ := isomSpace_iso_isomPointwise R
    obtain ⟨j, hj⟩ := h1 U s
    set p := (show U.unop ⟶ T from R.isomToBase.app U s) with hp
    have hm : Nonempty ((am.app ⟨U⟩).toFunctor.obj (mapObj p) ≅
        (bm.app ⟨U⟩).toFunctor.obj (mapObj p)) :=
      ⟨(mm.app ⟨U⟩).toFunctor.mapIso j⟩
    rw [mapObj_eq] at hm
    have := point_eq_of_iso (Y := Y) (T := U.unop) hm
    exact (schemeStack_hom_app_point am p).symm.trans (this.trans (schemeStack_hom_app_point bm p))
  let q₀ : R.isomSpace ⟶ yoneda.obj (equalizer βa βb) :=
    { app := fun U => ↾ fun s => equalizer.lift (R.isomToBase.app U s) (hfac U s)
      naturality := fun U V g => by
        refine ConcreteCategory.ext_apply fun s => ?_
        change equalizer.lift _ _ = g.unop ≫ equalizer.lift _ _
        apply equalizer.hom_ext
        rw [Category.assoc, equalizer.lift_ι, equalizer.lift_ι]
        exact ConcreteCategory.congr_hom (R.isomToBase.naturality g) s }
  have hq₀ : q₀ ≫ yoneda.map z = R.isomToBase := by
    apply CategoryTheory.NatTrans.ext
    funext U
    refine ConcreteCategory.ext_apply fun s => ?_
    change equalizer.lift (R.isomToBase.app U s) (hfac U s) ≫ equalizer.ι βa βb =
      R.isomToBase.app U s
    exact equalizer.lift_ι _ _
  -- the cover
  let w : pullback (z ≫ βa) π ⟶ equalizer βa βb := pullback.fst _ _
  let ε : pullback (z ≫ βa) π ⟶ E := pullback.snd _ _
  have haff : IsAffineHom w := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback (z ≫ βa) π).flip inferInstance
  have hflat : Flat w := MorphismProperty.of_isPullback (P := @Flat)
    (IsPullback.of_hasPullback (z ≫ βa) π).flip inferInstance
  have hlfp : LocallyOfFinitePresentation w :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation)
      (IsPullback.of_hasPullback (z ≫ βa) π).flip inferInstance
  have hsurj : Surjective w := MorphismProperty.of_isPullback (P := @Surjective)
    (IsPullback.of_hasPullback (z ≫ βa) π).flip inferInstance
  have hβ : (w ≫ z) ≫ βa = ε ≫ π := by
    rw [Category.assoc]
    exact pullback.condition
  have hβ' : (w ≫ z) ≫ βb = ε ≫ π := by
    rw [Category.assoc, show z ≫ βb = z ≫ βa from (equalizer.condition βa βb).symm]
    exact pullback.condition
  obtain ⟨xt, hxs, hxf⟩ := exists_lift_over_point mm π a (w ≫ z) ε hβ
  obtain ⟨yt, hys, hyf⟩ := exists_lift_over_point mm π b (w ≫ z) ε hβ'
  refine ⟨_, z, q₀, _, w, ε, xt, yt, hz, hq₀, haff, hflat, hlfp, hsurj, hxs, hys, hxf, hyf,
    fun R₁ => ?_⟩
  let F₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} mm
    (schemeStackMap π : (schemeStack E).toSchPseudofunctor ⟶
      (schemeStack Y).toSchPseudofunctor)
  have hsnd : ∀ (U : Scheme.{u}ᵒᵖ)
      (o : (schemeStack (pullback (z ≫ βa) π)).toSchPseudofunctor.obj ⟨U⟩),
      Nonempty (((xt.app ⟨U⟩).toFunctor.obj o).snd ≅ ((yt.app ⟨U⟩).toFunctor.obj o).snd) := by
    intro U o
    obtain ⟨u₁⟩ := hxs U o
    obtain ⟨u₂⟩ := hys U o
    exact ⟨u₁ ≪≫ u₂.symm⟩
  have hF₁ : ∀ (U : Scheme.{u}) (p : U ⟶ pullback (z ≫ βa) π), Function.Bijective
      (fun j : (xt.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩ ≅
          (yt.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩ =>
        (F₁.app (.mk (op U))).toFunctor.mapIso j) := by
    intro U p
    have : ∀ x y : ((schemeStack E).toSchPseudofunctor.obj (.mk (op U))), Subsingleton (x ⟶ y) :=
      fun x y => inferInstanceAs (Subsingleton (x.down ⟶ y.down))
    have : ∀ x y : ((schemeStack Y).toSchPseudofunctor.obj (.mk (op U))), Subsingleton (x ⟶ y) :=
      fun x y => inferInstanceAs (Subsingleton (x.down ⟶ y.down))
    exact bijective_mapIso_fst _ _ _ _
      (hsnd (op U) (show ULift.{u + 1} (Discrete (U ⟶ _)) from ⟨⟨p⟩⟩))
  have hF₂ : ∀ (U : Scheme.{u}) (p : U ⟶ pullback (z ≫ βa) π), Function.Bijective
      (fun j : (xt.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩ ≅
          (yt.app (.mk (op U))).toFunctor.obj ⟨⟨p⟩⟩ =>
        (G.app (.mk (op U))).toFunctor.mapIso j) := fun U p =>
    hG (op U) _ _ (hsnd (op U) (show ULift.{u + 1} (Discrete (U ⟶ _)) from ⟨⟨p⟩⟩))
  obtain ⟨R₀⟩ := hrep _ (xt ≫ F₁) (yt ≫ F₁)
  obtain ⟨t, ht⟩ := isomSpace_iso_of_bijective_mapIso F₁ G hF₁ hF₂ R₀ R₁
  -- base change of `Isom(a, b)` along the cover
  have hab : ∀ (c : (schemeStack T).toSchPseudofunctor ⟶ M)
      (ct : (schemeStack (pullback (z ≫ βa) π)).toSchPseudofunctor ⟶
        TauCeti.Stack.twoFiberProduct.{u + 1, u} mm
          (schemeStackMap π : (schemeStack E).toSchPseudofunctor ⟶
            (schemeStack Y).toSchPseudofunctor)),
      (∀ (U : Scheme.{u}ᵒᵖ)
        (o : (schemeStack (pullback (z ≫ βa) π)).toSchPseudofunctor.obj ⟨U⟩),
        Nonempty (((ct.app ⟨U⟩).toFunctor.obj o).fst ≅
          (c.app ⟨U⟩).toFunctor.obj (((schemeStackMap (w ≫ z)).app ⟨U⟩).toFunctor.obj o))) →
      Nonempty ((c.app (.mk (op (pullback (z ≫ βa) π)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (pullback (z ≫ βa) π ⟶ T)) from ⟨⟨w ≫ z⟩⟩) ≅
        ((ct ≫ F₁).app (.mk (op (pullback (z ≫ βa) π)))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (pullback (z ≫ βa) π ⟶ pullback (z ≫ βa) π)) from
            ⟨⟨𝟙 _⟩⟩)) := by
    intro c ct hct
    obtain ⟨u₁⟩ := hct (op (pullback (z ≫ βa) π))
      (show ULift.{u + 1} (Discrete (pullback (z ≫ βa) π ⟶ pullback (z ≫ βa) π)) from
        ⟨⟨𝟙 _⟩⟩)
    have h2 : ((schemeStackMap (w ≫ z)).app
          (.mk (op (pullback (z ≫ βa) π)))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (pullback (z ≫ βa) π ⟶ pullback (z ≫ βa) π)) from
          ⟨⟨𝟙 _⟩⟩) =
        (show ULift.{u + 1} (Discrete (pullback (z ≫ βa) π ⟶ T)) from ⟨⟨w ≫ z⟩⟩) := by
      change (show ULift.{u + 1} (Discrete (pullback (z ≫ βa) π ⟶ T)) from
        ⟨⟨𝟙 _ ≫ w ≫ z⟩⟩) = _
      rw [Category.id_comp]
    exact ⟨(eqToIso (congrArg (c.app (.mk (op (pullback (z ≫ βa) π)))).toFunctor.obj h2)).symm
      ≪≫ u₁.symm⟩
  obtain ⟨c, hc⟩ := pullback_isomToBase_iso_of_etale_cover R (w ≫ z) (𝟙 _) R₀
    (hab a xt hxf) (hab b yt hyf)
  have hpb : IsPullback (pullback.fst q₀ (yoneda.map w)) (pullback.snd q₀ (yoneda.map w))
      R.isomToBase (yoneda.map (w ≫ z)) := by
    rw [← hq₀, Functor.map_comp]
    exact IsPullback.of_isLimit (pullbackIsPullbackOfCompMono q₀ (yoneda.map w) (yoneda.map z))
  refine ⟨hpb.isoPullback ≪≫ c ≪≫
    asIso (pullback.fst R₀.isomToBase (yoneda.map (𝟙 _))) ≪≫ t, ?_⟩
  have h4 : pullback.fst R₀.isomToBase (yoneda.map (𝟙 (pullback (z ≫ βa) π))) ≫
      R₀.isomToBase = pullback.snd _ _ := by
    rw [pullback.condition, yoneda.map_id, Category.comp_id]
  change (hpb.isoPullback.hom ≫ c.hom ≫
    pullback.fst R₀.isomToBase (yoneda.map (𝟙 _)) ≫ t.hom) ≫ R₁.isomToBase = _
  rw [Category.assoc, Category.assoc, Category.assoc, ht, h4, hc, hpb.isoPullback_hom_snd]

/-- After restricting to a closed subscheme of the test scheme and passing to an fppf cover of it,
the isomorphism space of two objects of the mixed quotient becomes the isomorphism space of two
objects of the action quotient. -/
@[blueprint "stack_action_mixed_isom_cover"]
theorem stackActionMixed_isom_cover {k : Type u} [Field k]
    {S : Scheme.{u}} (hS : S = Spec (CommRingCat.of k))
    (G : Grp (Over S)) [IsAffineHom G.X.hom] [Flat G.X.hom]
    [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : Over S) [IsSeparated B.hom]
    (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (hM : IsAlgebraicStack (stackActionMixedQuotient G X A B P).X)
    {T : Scheme.{u}}
    (a b : StackInGroupoids.Hom (schemeStack T) (stackActionMixedQuotient G X A B P).X)
    (R : SpaceRep a b) :
    let Y := StackOver.ofSlice X.val X.property.1 X.property.2
    ∃ (Z : Scheme.{u}) (z : Z ⟶ T) (q₀ : R.isomSpace ⟶ yoneda.obj Z)
      (T' : Scheme.{u}) (w : T' ⟶ Z) (x y : StackInGroupoids.Hom (schemeStack T') Y.X),
      IsClosedImmersion z ∧ q₀ ≫ yoneda.map z = R.isomToBase ∧ IsAffineHom w ∧ Flat w ∧
      LocallyOfFinitePresentation w ∧ Surjective w ∧
      Y.str ((x.app ⟨op T'⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩)) =
        Y.str ((y.app ⟨op T'⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩)) ∧
      ∀ R₁ : SpaceRep x y, ∃ f : pullback q₀ (yoneda.map w) ≅ R₁.isomSpace,
        f.hom ≫ R₁.isomToBase = pullback.snd q₀ (yoneda.map w) := by
  intro Y
  let BP := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map P.E.hom))
  let BB := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))
  let bp : StackOver.Hom BP BB := StackOver.Hom.mk' (schemeStackMap P.π.left)
    (fun T x => by
      change (pt (yoneda.obj P.E.left) x ≫ P.π.left) ≫ B.hom =
        pt (yoneda.obj P.E.left) x ≫ P.E.hom
      rw [Category.assoc, P.π.w])
  let m := stackActionMixedQuotientToBase G X A B P
  obtain ⟨e, he, i, hi⟩ := stackActionMixedQuotient_trivializes G X A B P
  change StackInGroupoids.Hom (StackOver.twoFibreProduct m bp).X
    (StackInGroupoids.twoFiberProduct Y.toBase BP.toBase) at e
  have : B.left.IsSeparated := by
    subst hS
    exact ⟨by rw [← terminal.comp_from B.hom]; infer_instance⟩
  have := P.isTorsor
  have : IsAffineHom P.π.left := fppfTorsor_isAffineHom (G := G.X) P.π
  have : Flat P.π.left := P.isTorsor.isFlat
  have : LocallyOfFinitePresentation P.π.left := P.isTorsor.locallyOfFinitePresentation
  have : Surjective P.π.left := P.isTorsor.isSurjective
  let M := (stackActionMixedQuotient G X A B P).X.toSchPseudofunctor
  let mm : M ⟶ (schemeStack B.left).toSchPseudofunctor := m.left
  let π' : (schemeStack P.E.left).toSchPseudofunctor ⟶ (schemeStack B.left).toSchPseudofunctor :=
    schemeStackMap P.π.left
  let L := TauCeti.Stack.twoFiberProduct.{u + 1, u} mm π'
  let RR := TauCeti.Stack.twoFiberProduct.{u + 1, u} Y.toBase BP.toBase
  let e' : L ⟶ RR := e
  let G₂ : L ⟶ Y.X.toSchPseudofunctor :=
    e' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} Y.toBase BP.toBase
  have hsndR : ∀ (U : Scheme.{u}ᵒᵖ) (o : L.obj ⟨U⟩),
      Nonempty (((e'.app ⟨U⟩).toFunctor.obj o).snd ≅ o.snd) := by
    intro U o
    have := hi (.mk U)
    exact ⟨(Cat.Hom.toNatIso (asIso (i.app (.mk U)))).app o⟩
  have hG : ∀ (U : Scheme.{u}ᵒᵖ) (o o' : L.obj ⟨U⟩), Nonempty (o.snd ≅ o'.snd) →
      Function.Bijective (fun j : o ≅ o' => (G₂.app ⟨U⟩).toFunctor.mapIso j) := by
    intro U o o' h
    have : ∀ x y : (BP.X.toSchPseudofunctor.obj ⟨U⟩), Subsingleton (x ⟶ y) :=
      fun x y => inferInstanceAs (Subsingleton (x.down ⟶ y.down))
    have : ∀ x y : ((schemeStack S).toSchPseudofunctor.obj ⟨U⟩), Subsingleton (x ⟶ y) :=
      fun x y => inferInstanceAs (Subsingleton (x.down ⟶ y.down))
    have : (e'.app ⟨U⟩).toFunctor.IsEquivalence := he U
    have h1 := ((Functor.FullyFaithful.ofFullyFaithful (e'.app ⟨U⟩).toFunctor).isoEquiv
      (X := o) (Y := o')).bijective
    obtain ⟨v₁⟩ := hsndR U o
    obtain ⟨v₂⟩ := hsndR U o'
    obtain ⟨v⟩ := h
    exact (bijective_mapIso_fst _ _ _ _ ⟨v₁ ≪≫ v ≪≫ v₂.symm⟩).comp h1
  have hrep : ∀ (V : Scheme.{u}) (c d : (schemeStack V).toSchPseudofunctor ⟶ M),
      Nonempty (SpaceRep c d) := fun V c d => by
    obtain ⟨R₀, -⟩ := (hM.diagonal _ c).2.2 _ d
    exact ⟨R₀⟩
  obtain ⟨Z, z, q₀, T', w, ε, xt, yt, hz, hq₀, haff, hflat, hlfp, hsurj, hxs, hys, _hxf, _hyf,
    hR⟩ :=
    isom_cover_generic mm P.π.left G₂ hG hrep a b R
  refine ⟨Z, z, q₀, T', w, xt ≫ G₂, yt ≫ G₂, hz, hq₀, haff, hflat, hlfp, hsurj, ?_, hR⟩
  -- both objects of the action quotient have the structure map of the cover
  have hstr : ∀ ct : (schemeStack T').toSchPseudofunctor ⟶ L,
      (∀ (U : Scheme.{u}ᵒᵖ) (o : (schemeStack T').toSchPseudofunctor.obj ⟨U⟩),
        Nonempty (((ct.app ⟨U⟩).toFunctor.obj o).snd ≅
          ((schemeStackMap ε).app ⟨U⟩).toFunctor.obj o)) →
      Y.str (((ct ≫ G₂).app ⟨op T'⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 _⟩⟩)) = ε ≫ P.E.hom := by
    intro ct hct
    let o₀ : ULift.{u + 1} (Discrete (T' ⟶ T')) := ⟨⟨𝟙 _⟩⟩
    let o := (ct.app ⟨op T'⟩).toFunctor.obj o₀
    let r := (e'.app ⟨op T'⟩).toFunctor.obj o
    have h1 : Y.str r.fst = BP.str r.snd := hom_eq (yoneda.obj S) r.iso.hom
    have h2 : Nonempty (r.snd ≅ ((schemeStackMap ε).app ⟨op T'⟩).toFunctor.obj o₀) := by
      obtain ⟨u₁⟩ := hsndR (op T') o
      obtain ⟨u₂⟩ := hct (op T') o₀
      exact ⟨u₁ ≪≫ u₂⟩
    have h3 := point_eq_of_iso (Y := P.E.left) (T := T') h2
    change Y.str r.fst = _
    rw [h1]
    change (show ULift.{u + 1} (Discrete (T' ⟶ P.E.left)) from r.snd).down.as ≫ P.E.hom = _
    rw [h3]
    change (𝟙 _ ≫ ε) ≫ P.E.hom = _
    rw [Category.id_comp]
  exact (hstr xt hxs).trans (hstr yt hys).symm

end HodgeAtoms.Stack
