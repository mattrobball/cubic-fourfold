module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fibres_groupoid

import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `X` be a groupoid-valued pseudofunctor on schemes, `F` a presheaf of sets on its total
category and `G ⊆ F` a subpresheaf whose membership is an open condition: for every point `x`
of `X` over a scheme `T` and every `s ∈ F(x)` there is an open `W ⊆ T` such that, for every
arrow `f : x' ⟶ x`, the restriction of `s` along `f` lies in `G` exactly when the underlying
scheme map of `f` lands in `W`. Then the induced map of total stacks
`totalStack G ⟶ totalStack F` is a representable open immersion. -/
@[blueprint "total_stack_subfunctor_representable_open_immersion"]
theorem totalStackSubfunctor_representableOpenImmersion
    {X : SchPseudofunctor.{u}} (hX : IsGroupoidValued X)
    (F : X.CoGrothendieckᵒᵖ ⥤ Type u) (G : Subfunctor F)
    (hG : ∀ (x : X.CoGrothendieck) (s : F.obj (op x)), ∃ W : x.base.Opens,
      ∀ {x' : X.CoGrothendieck} (f : x' ⟶ x),
        F.map f.op s ∈ G.obj (op x') ↔ Set.range f.base ⊆ (W : Set x.base)) :
    representableOpenImmersion (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F))
      (totalStack (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} G.toFunctor)) (totalStackPresheafMap G.ι) := by
  have hgroup (P : X.CoGrothendieckᵒᵖ ⥤ Type u) :
      IsGroupoidValued (totalStack (Pseudofunctor.ofPresheaf.{u + 1} P)) := by
    intro T
    exact totalStack_fibres_groupoid X (Pseudofunctor.ofPresheaf.{u + 1} P)
      hX (fun _ => inferInstance) T
  refine ⟨hgroup G.toFunctor, hgroup F, ?_⟩
  intro T t
  have hrep : ∃ R : SpaceRep (totalStackPresheafMap G.ι) t,
      ∃ (U : Scheme.{u}) (e : R.space ≅ yoneda.obj U),
        IsOpenImmersion (yoneda.preimage (e.inv ≫ R.toBase)) := by
    let Y := (schemeStack T).toSchPseudofunctor
    let I := totalStackPresheafMap G.ι
    let point {b : Scheme.{u}ᵒᵖ} (p : Y.obj ⟨b⟩) : b.unop ⟶ T :=
      Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b p
    let fromMap {b : Scheme.{u}ᵒᵖ} (a : b.unop ⟶ T) : Y.obj ⟨b⟩ :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm a
    have point_fromMap {b : Scheme.{u}ᵒᵖ} (a : b.unop ⟶ T) :
        point (fromMap a) = a := Equiv.apply_symm_apply _ _
    let z₀ := (t.app ⟨op T⟩).toFunctor.obj (fromMap (𝟙 T))
    obtain ⟨W, hW⟩ := hG ⟨T, z₀.base⟩ z₀.fiber.down.as
    -- Every test point is the restriction of the identity point along its underlying map.
    have htest {b : Scheme.{u}ᵒᵖ} (p : Y.obj ⟨b⟩) :
        let z := (t.app ⟨b⟩).toFunctor.obj p
        z.fiber.down.as ∈ G.obj (op ⟨b.unop, z.base⟩) ↔
          Set.range (point p) ⊆ (W : Set T) := by
      let k : (⟨b.unop, p⟩ : Y.CoGrothendieck) ⟶ ⟨T, fromMap (𝟙 T)⟩ :=
        ⟨point p, eqToHom (Pseudofunctor.eq_map_obj_ofPresheaf_objEquiv_symm_id T p)⟩
      let r := (Pseudofunctor.CoGrothendieck.map t).map k
      let f := (Pseudofunctor.CoGrothendieck.map
        (totalStackProj (Pseudofunctor.ofPresheaf.{u + 1} F))).map r
      have hs := totalStackPresheafMap_natural (𝟙 F) r
      simp only [NatTrans.id_app] at hs
      have hf : f.base = point p := by
        rw [Pseudofunctor.CoGrothendieck.map_map_base,
          Pseudofunctor.CoGrothendieck.map_map_base]
      have hs' : ((t.app ⟨b⟩).toFunctor.obj p).fiber.down.as =
          F.map f.op z₀.fiber.down.as := hs
      change ((t.app ⟨b⟩).toFunctor.obj p).fiber.down.as ∈ _ ↔ _
      rw [hs', ← hf]
      exact hW f
    let PB (b : Scheme.{u}ᵒᵖ) :=
      Limits.CategoricalPullback (I.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
    have range_subset {b : Scheme.{u}ᵒᵖ} (c : PB b) :
        Set.range (point c.snd) ⊆ (W : Set T) := by
      apply (htest c.snd).mp
      have e := (eqToIso (totalStackPresheafMap_app_obj G.ι ⟨b⟩ c.fst)).symm ≪≫ c.iso
      have h := Discrete.eq_of_hom e.inv.fiber
      rw [h]
      exact G.map _ c.fst.fiber.down.as.property
    -- The open inclusion itself gives an object from which all its test points are obtained.
    let q : Y.obj ⟨op W.toScheme⟩ := fromMap W.ι
    have hq : Set.range (point q) ⊆ (W : Set T) := by
      rw [point_fromMap, Scheme.Opens.range_ι]
    let z := (t.app ⟨op W.toScheme⟩).toFunctor.obj q
    let zG : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} G.toFunctor)).obj
        ⟨op W.toScheme⟩ := ⟨z.base, ULift.up (Discrete.mk ⟨z.fiber.down.as, (htest q).mpr hq⟩)⟩
    let c₀ : PB (op W.toScheme) :=
      ⟨zG, q, eqToIso (totalStackPresheafMap_app_obj G.ι ⟨op W.toScheme⟩ zG)⟩
    let D := Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj W.toScheme)
    let ψ {b : Scheme.{u}ᵒᵖ} (x : D.obj ⟨b⟩) : b.unop ⟶ W.toScheme :=
      Pseudofunctor.ofPresheaf.objEquiv b x
    let π (b : Scheme.{u}ᵒᵖ) : PB b ⥤ Y.obj ⟨b⟩ :=
      Limits.CategoricalPullback.π₂ _ _
    have inclFaithful (b : Scheme.{u}ᵒᵖ) : (I.app ⟨b⟩).toFunctor.Faithful := by
      constructor
      intro x y f g h
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ Discrete.hom_eq
      exact (totalStackPresheafMap_app_map_base G.ι ⟨b⟩ f).symm.trans
        ((congrArg Pseudofunctor.CoGrothendieck.Hom.base h).trans
          (totalStackPresheafMap_app_map_base G.ι ⟨b⟩ g))
    have inclFull (b : Scheme.{u}ᵒᵖ) : (I.app ⟨b⟩).toFunctor.Full := by
      constructor
      intro x y h
      have hh := Discrete.eq_of_hom h.fiber
      let g : x ⟶ y := ⟨h.base, Discrete.eqToHom (Subtype.ext hh)⟩
      refine ⟨g, Pseudofunctor.CoGrothendieck.Hom.ext _ _ ?_ Discrete.hom_eq⟩
      exact totalStackPresheafMap_app_map_base G.ι ⟨b⟩ g
    let ff (b : Scheme.{u}ᵒᵖ) : (π b).FullyFaithful := by
      letI := inclFull b
      letI := inclFaithful b
      letI : (π b).Full := Limits.CategoricalPullback.full_π₂ _ _
      letI : (π b).Faithful := Limits.CategoricalPullback.faithful_π₂ _ _
      exact Functor.FullyFaithful.ofFullyFaithful _
    have unique {b : Scheme.{u}ᵒᵖ} {a c : PB b} (f g : a ⟶ c) : f = g :=
      (ff b).map_injective Discrete.hom_eq
    let liftIso {b : Scheme.{u}ᵒᵖ} {a c : PB b}
        (h : point ((π b).obj a) = point ((π b).obj c)) : a ≅ c :=
      (ff b).preimageIso (Pseudofunctor.ofPresheaf.isoMk h)
    let obj {b : Scheme.{u}ᵒᵖ} (x : D.obj ⟨b⟩) : PB b :=
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} I t (ψ x).op).obj c₀
    have obj_snd {b : Scheme.{u}ᵒᵖ} (x : D.obj ⟨b⟩) :
        point (obj x).snd = ψ x ≫ W.ι := by
      dsimp only [obj]
      rw [TauCeti.Stack.twoFiberProduct.map_obj_snd]
      change point (((Y.map (ψ x).op.toLoc).toFunctor).obj q) = _
      exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj _ q).trans
        (congrArg (ψ x ≫ ·) (point_fromMap W.ι))
    let E (b : Scheme.{u}ᵒᵖ) : D.obj ⟨b⟩ ⥤ PB b :=
      { obj := obj
        map := fun {x y} f => (liftIso ((obj_snd x).trans
          ((congrArg (· ≫ W.ι) (Pseudofunctor.ofPresheaf.eq_of_hom f)).trans
            (obj_snd y).symm))).hom
        map_id := fun _ => unique _ _
        map_comp := fun _ _ => unique _ _ }
    have hE (b : Scheme.{u}ᵒᵖ) : (E b).IsEquivalence :=
      { faithful := ⟨fun _ => Subsingleton.elim _ _⟩
        full := ⟨fun {x y} f => by
          have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) ((π b).map f)
          have hxy : ψ x ≫ W.ι = ψ y ≫ W.ι :=
            (obj_snd x).symm.trans (h.trans (obj_snd y))
          exact ⟨Pseudofunctor.ofPresheaf.homMk ((cancel_mono W.ι).mp hxy), unique _ _⟩⟩
        essSurj := ⟨fun c => by
          have hr := range_subset c
          rw [← Scheme.Opens.range_ι] at hr
          let m := IsOpenImmersion.lift W.ι (point c.snd) hr
          let x : D.obj ⟨b⟩ := (Pseudofunctor.ofPresheaf.objEquiv b).symm m
          refine ⟨x, ⟨liftIso ((obj_snd x).trans ?_)⟩⟩
          have hx : ψ x = m := Equiv.apply_symm_apply _ _
          rw [hx]
          exact IsOpenImmersion.lift_fac W.ι (point c.snd) hr⟩ }
    have hnat {b b' : Scheme.{u}ᵒᵖ} (g : b ⟶ b') :
        (D.map g.toLoc).toFunctor ⋙ E b' ≅ E b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} I t g := by
      refine NatIso.ofComponents (fun x => liftIso ?_) (fun _ => unique _ _)
      change point (obj ((D.map g.toLoc).toFunctor.obj x)).snd =
        point ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} I t g).obj (obj x)).snd
      rw [obj_snd, TauCeti.Stack.twoFiberProduct.map_obj_snd]
      have hD : ψ ((D.map g.toLoc).toFunctor.obj x) = g.unop ≫ ψ x :=
        Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj _ _
      have hY : point ((Y.map g.toLoc).toFunctor.obj (obj x).snd) =
          g.unop ≫ point (obj x).snd :=
        Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj _ _
      rw [hD, hY, obj_snd, Category.assoc]
    let R : SpaceRep I t :=
      { space := yoneda.obj W.toScheme
        isAlgebraicSpace := Spaces.IsAlgebraicSpace.yoneda_obj _
        equiv := E
        isEquivalence := hE
        naturality := hnat }
    refine ⟨R, W.toScheme, Iso.refl R.space, ?_⟩
    have hbase : R.toBase = yoneda.map W.ι := by
      ext b x
      refine (SpaceRep.toBase_app R b x).trans ?_
      rw [SpaceRep.objOf_eq]
      exact obj_snd (ULift.up (Discrete.mk x))
    have hπ : (Iso.refl R.space).inv ≫ R.toBase = yoneda.map W.ι :=
      (Category.id_comp R.toBase).trans hbase
    rw [hπ, Functor.preimage_map]
    infer_instance
  exact hrep

end HodgeAtoms.Stack
