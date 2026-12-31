module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.Topology.KrullDimension

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- A representation of the 2-fibre product of two morphisms from schemes
to a Deligne--Mumford stack over a scheme `B` is isomorphic, compatibly
with the two projections, to the pointwise isomorphism presheaf of the two
composites to the stack over the fibre product of the two schemes over `B`.
-/
@[blueprint "flat_proper_atlas_fibre_iso_presheaf"]
theorem flatProperAtlasFibreIsoPresheaf {B : Scheme.{u}}
    {X : StackOver B}
    (hDM : IsDeligneMumford X.X)
    (U : Scheme.{u})
    (f : StackInGroupoids.Hom (schemeStack U) X.X)
    (T : Scheme.{u})
    (t : StackInGroupoids.Hom (schemeStack T) X.X) :
    ∃ (R : SpaceRep f t)
      (isoB : R.space ≅ StacksBridge.isomPointwise
        ((schemeStackMap (Limits.pullback.fst
            (X.str ((f.app (.mk (op U))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 U))))
            (X.str ((t.app (.mk (op T))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 T)))))).vcomp f)
        ((schemeStackMap (Limits.pullback.snd
            (X.str ((f.app (.mk (op U))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 U))))
            (X.str ((t.app (.mk (op T))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 T)))))).vcomp t)),
      isoB.inv ≫ R.toBase =
        StacksBridge.isomPointwiseToBase _ _ ≫
          yoneda.map (Limits.pullback.snd
            (X.str ((f.app (.mk (op U))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 U))))
            (X.str ((t.app (.mk (op T))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 T))))) ∧
      isoB.inv ≫ R.toSource =
        StacksBridge.isomPointwiseToBase _ _ ≫
          yoneda.map (Limits.pullback.fst
            (X.str ((f.app (.mk (op U))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 U))))
            (X.str ((t.app (.mk (op T))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 T))))) := by
  have hrep := scheme_to_DMStack_representable hDM U f
  obtain ⟨-, -, hRexists⟩ := hrep
  obtain ⟨R, -⟩ := hRexists T t
  let φ : U ⟶ B :=
    X.str ((f.app (.mk (op U))).toFunctor.obj (StacksBridge.mapObj (𝟙 U)))
  let ψ : T ⟶ B :=
    X.str ((t.app (.mk (op T))).toFunctor.obj
      (StacksBridge.mapObj (𝟙 T)))
  let W' : Scheme.{u} := Limits.pullback φ ψ
  let pr1 : W' ⟶ U := Limits.pullback.fst φ ψ
  let pr2 : W' ⟶ T := Limits.pullback.snd φ ψ
  let a' : StackInGroupoids.Hom (schemeStack W') X.X :=
    (schemeStackMap pr1).vcomp f
  let b' : StackInGroupoids.Hom (schemeStack W') X.X :=
    (schemeStackMap pr2).vcomp t
  -- The structure map is invariant under isomorphism in a fibre.
  have hstrIso : ∀ {T₀ : Scheme.{u}} {x y : X.X.toSchPseudofunctor.obj (.mk (op T₀))},
      (x ≅ y) → X.str x = X.str y := by
    intro T₀ x y e
    exact StacksBridge.str_eq_of_hom X e.hom
  -- The structure map of a restricted object is the composite with the structure map.
  have hstrMap : ∀ {S T₀ : Scheme.{u}} (u : T₀ ⟶ S)
      (y : X.X.toSchPseudofunctor.obj (.mk (op S))),
      X.str (((X.X.toSchPseudofunctor).map u.op.toLoc).toFunctor.obj y) = u ≫ X.str y := by
    intro S T₀ u y
    exact StacksBridge.str_pullback X u y
  -- The structure map of the value of `f` at `u` is `u ≫ φ`, and similarly for `t`.
  have hstrF : ∀ {b : Scheme.{u}} (u : b ⟶ U),
      X.str ((f.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u)) = u ≫ φ := by
    intro b u
    have e := StacksBridge.appCompIso f u (𝟙 U)
    simp only [Category.comp_id] at e
    calc X.str ((f.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u))
        = X.str (((X.X.toSchPseudofunctor).map u.op.toLoc).toFunctor.obj
            ((f.app (.mk (op U))).toFunctor.obj (StacksBridge.mapObj (𝟙 U)))) := hstrIso e
      _ = u ≫ X.str ((f.app (.mk (op U))).toFunctor.obj (StacksBridge.mapObj (𝟙 U))) :=
          hstrMap u _
      _ = u ≫ φ := rfl
  have hstrR : ∀ {b : Scheme.{u}} (s : b ⟶ T),
      X.str ((t.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s)) = s ≫ ψ := by
    intro b s
    have e := StacksBridge.appCompIso t s (𝟙 T)
    simp only [Category.comp_id] at e
    calc X.str ((t.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s))
        = X.str (((X.X.toSchPseudofunctor).map s.op.toLoc).toFunctor.obj
            ((t.app (.mk (op T))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 T)))) := hstrIso e
      _ = s ≫ X.str ((t.app (.mk (op T))).toFunctor.obj
            (StacksBridge.mapObj (𝟙 T))) := hstrMap s _
      _ = s ≫ ψ := rfl
  -- An isomorphism in `X` between values of `f` and `t` forces the structure maps to agree.
  have hS1 : ∀ {b : Scheme.{u}} (u : b ⟶ U) (s : b ⟶ T),
      ((f.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u) ≅
        (t.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s)) → u ≫ φ = s ≫ ψ := by
    intro b u s i
    rw [← hstrF u, ← hstrR s]
    exact hstrIso i
  -- Values of the composites `a'`, `b'` at a map to `W'`.
  have hAobj : ∀ {b : Scheme.{u}} (t : b ⟶ W'),
      (a'.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj t) =
        (f.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj (t ≫ pr1)) := by
    intro b t
    have hst : ((schemeStackMap pr1).app (.mk (op b))).toFunctor.obj
        (StacksBridge.mapObj t) = StacksBridge.mapObj (t ≫ pr1) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op b)).injective
      simp only [HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
      rfl
    exact congrArg (f.app (.mk (op b))).toFunctor.obj hst
  have hBobj : ∀ {b : Scheme.{u}} (t₀ : b ⟶ W'),
      (b'.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj t₀) =
        (t.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj (t₀ ≫ pr2)) := by
    intro b t₀
    have hst : ((schemeStackMap pr2).app (.mk (op b))).toFunctor.obj
        (StacksBridge.mapObj t₀) = StacksBridge.mapObj (t₀ ≫ pr2) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj T) (op b)).injective
      simp only [HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
      rfl
    exact congrArg (t.app (.mk (op b))).toFunctor.obj hst
  -- Components of points of `R` under its representing equivalence.
  have hobjOfFst : ∀ {b : Schemeᵒᵖ} (x : R.space.obj b),
      (R.objOf x).fst = StacksBridge.mapObj (R.toSource.app b x) := by
    intro b x
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).injective
    rw [StacksBridge.mapObj_eq, R.objOf_eq]
    exact (R.toSource_app b x).symm
  have hobjOfSnd : ∀ {b : Schemeᵒᵖ} (x : R.space.obj b),
      (R.objOf x).snd = StacksBridge.mapObj (R.toBase.app b x) := by
    intro b x
    apply (Pseudofunctor.ofPresheaf.objEquiv
      (P := yoneda.obj T) b).injective
    rw [StacksBridge.mapObj_eq]
    exact (R.toBase_app b x).symm
  have hobjPoint : ∀ {b : Schemeᵒᵖ}
      (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Nonempty (R.objOf (R.pointOf c) ≅ c) := by
    intro b c
    haveI := R.isEquivalence b
    exact ⟨(R.equiv b).asEquivalence.counitIso.app c⟩
  have hpointFst : ∀ {b : Schemeᵒᵖ} {uu : b.unop ⟶ U}
      {ss : b.unop ⟶ T}
      (i : (f.app ⟨b⟩).toFunctor.obj (StacksBridge.mapObj uu) ≅
        (t.app ⟨b⟩).toFunctor.obj (StacksBridge.mapObj ss)),
      R.toSource.app b (R.pointOf ⟨StacksBridge.mapObj uu, StacksBridge.mapObj ss, i⟩) =
        uu ∧
      R.toBase.app b (R.pointOf ⟨StacksBridge.mapObj uu, StacksBridge.mapObj ss, i⟩) =
        ss := by
    intro b uu ss i
    obtain ⟨e⟩ := hobjPoint ⟨StacksBridge.mapObj uu, StacksBridge.mapObj ss, i⟩
    constructor
    · rw [R.toSource_app, ← R.objOf_eq]
      have h := Pseudofunctor.ofPresheaf.eq_of_hom e.hom.fst
      simp only [StacksBridge.mapObj_eq, Opposite.op_unop] at h ⊢
      exact h
    · rw [R.toBase_app]
      have h := Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
      simp only [StacksBridge.mapObj_eq, Opposite.op_unop] at h ⊢
      exact h
  -- Casts of fibre isomorphisms along equalities of components agree.
  have hcastIso : ∀ {b : Schemeᵒᵖ} {S₁ S₂ : Scheme.{u}}
      {α : (schemeStack S₁).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor}
      {β : (schemeStack S₂).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor}
      {p₁ : b.unop ⟶ S₁} {p₂ : b.unop ⟶ S₂}
      {c d : CategoricalPullback (α.app ⟨b⟩).toFunctor (β.app ⟨b⟩).toFunctor}
      (hc1 : c.fst = StacksBridge.mapObj p₁) (hc2 : c.snd = StacksBridge.mapObj p₂)
      (hd1 : d.fst = StacksBridge.mapObj p₁) (hd2 : d.snd = StacksBridge.mapObj p₂)
      (e : c ≅ d),
      (eqToIso (congrArg (α.app ⟨b⟩).toFunctor.obj hc1)).symm ≪≫ c.iso ≪≫
          eqToIso (congrArg (β.app ⟨b⟩).toFunctor.obj hc2) =
        (eqToIso (congrArg (α.app ⟨b⟩).toFunctor.obj hd1)).symm ≪≫ d.iso ≪≫
          eqToIso (congrArg (β.app ⟨b⟩).toFunctor.obj hd2) := by
    intro b S₁ S₂ α β p₁ p₂ c d hc1 hc2 hd1 hd2 e
    obtain ⟨x1, y1, e1⟩ := c
    obtain ⟨x2, y2, e2⟩ := d
    cases hc1
    cases hc2
    cases hd1
    cases hd2
    have hfst : e.hom.fst = 𝟙 _ := Discrete.hom_eq
    have hsnd : e.hom.snd = 𝟙 _ := Discrete.hom_eq
    have hw := e.hom.w
    rw [hfst, hsnd] at hw
    apply Iso.ext
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.inv,
      CategoryTheory.eqToIso.hom]
    erw [show eqToHom (congrArg (α.app ⟨b⟩).toFunctor.obj
          (Eq.refl (StacksBridge.mapObj p₁))).symm = 𝟙 _ from eqToHom_refl _ _,
      show eqToHom (congrArg (β.app ⟨b⟩).toFunctor.obj
          (Eq.refl (StacksBridge.mapObj p₂))) = 𝟙 _ from eqToHom_refl _ _]
    erw [Category.id_comp, Category.comp_id, Category.id_comp, Category.comp_id]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id] at hw
    exact hw.symm
  have hcastCongr : ∀ {C : Type (u + 1)} [Category.{u} C] {S : Type u} {A B : S → C}
      {α β : S} (h : α = β) (i : A α ≅ B α),
      cast (congrArg (fun q => A q ≅ B q) h) i =
        (eqToIso (congrArg A h)).symm ≪≫ i ≪≫ eqToIso (congrArg B h) := by
    intro C _ S A B α β h i
    cases h
    simp
  have heqId : ∀ {C : Type (u + 1)} [Category.{u} C] {X : C} (p : X = X),
      eqToHom p = 𝟙 X :=
    fun p => eqToHom_refl _ p
  -- The two pointwise maps between `R.space` and the pointwise Isom presheaf.
  let toPW : ∀ (b : Schemeᵒᵖ) (x : R.space.obj b),
      (StacksBridge.isomPointwise a' b').obj b := fun b x =>
    ⟨Limits.pullback.lift (R.toSource.app b x) (R.toBase.app b x)
        (hS1 _ _ (eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj (hobjOfFst x).symm) ≪≫
          (R.objOf x).iso ≪≫
          eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj (hobjOfSnd x)))),
      eqToIso (hAobj _) ≪≫
        (eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
            (congrArg StacksBridge.mapObj (Limits.pullback.lift_fst _ _ _))) ≪≫
          eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj (hobjOfFst x).symm) ≪≫
          (R.objOf x).iso ≪≫
          eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj (hobjOfSnd x)) ≪≫
          eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
            (congrArg StacksBridge.mapObj (Limits.pullback.lift_snd _ _ _))).symm) ≪≫
        (eqToIso (hBobj _)).symm⟩
  let fromPW : ∀ (b : Schemeᵒᵖ) (y : (StacksBridge.isomPointwise a' b').obj b),
      R.space.obj b := fun b y =>
    R.pointOf ⟨StacksBridge.mapObj (y.1 ≫ pr1), StacksBridge.mapObj (y.1 ≫ pr2),
      (eqToIso (hAobj y.1)).symm ≪≫ y.2 ≪≫ eqToIso (hBobj y.1)⟩
  -- A point of `R` from a map to `W'` whose components are the projections of `x`.
  have hpointObjCast : ∀ {b : Schemeᵒᵖ} (x : R.space.obj b) (t₀ : b.unop ⟶ W')
      (ht1 : t₀ ≫ pr1 = R.toSource.app b x) (ht2 : t₀ ≫ pr2 = R.toBase.app b x)
      (i : (a'.app ⟨b⟩).toFunctor.obj (StacksBridge.mapObj t₀) ≅
        (b'.app ⟨b⟩).toFunctor.obj (StacksBridge.mapObj t₀))
      (hi : (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀) =
        eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj (congrArg StacksBridge.mapObj ht1)) ≪≫
          eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj (hobjOfFst x).symm) ≪≫
          (R.objOf x).iso ≪≫
          eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj (hobjOfSnd x)) ≪≫
          eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj (congrArg StacksBridge.mapObj ht2.symm))),
      R.pointOf ⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
        (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩ = x := by
      intro b x t₀ ht1 ht2 i hi
      have hc1 : (⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
            (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩ :
            CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).fst =
          (R.objOf x).fst :=
        (congrArg StacksBridge.mapObj ht1).trans (hobjOfFst x).symm
      have hc2 : (⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
            (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩ :
            CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).snd =
          (R.objOf x).snd :=
        (congrArg StacksBridge.mapObj ht2).trans (hobjOfSnd x).symm
      refine ((R.pointOf_eq_iff).mpr ⟨CategoricalPullback.mkIso (eqToIso hc1)
        (eqToIso hc2) ?_⟩).trans (R.pointOf_objOf x)
      have hh := congrArg Iso.hom hi
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
        CategoryTheory.eqToIso.inv, eqToHom_map] at hh ⊢
      rw [hh]
      simp only [← Category.assoc, eqToHom_trans, heqId, Category.comp_id]
      simp only [Category.assoc, eqToHom_trans, heqId, Category.comp_id]
  have hhomInv : ∀ (b : Schemeᵒᵖ) (x : R.space.obj b), fromPW b (toPW b x) = x := by
      intro b x
      have hi : (eqToIso (hAobj (Limits.pullback.lift (R.toSource.app b x)
            (R.toBase.app b x) (hS1 _ _ (eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
              (hobjOfFst x).symm) ≪≫ (R.objOf x).iso ≪≫
              eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj (hobjOfSnd x))))))).symm ≪≫
          (eqToIso (hAobj _) ≪≫
            (eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
                (congrArg StacksBridge.mapObj (Limits.pullback.lift_fst _ _ _))) ≪≫
              eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj (hobjOfFst x).symm) ≪≫
              (R.objOf x).iso ≪≫
              eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj (hobjOfSnd x)) ≪≫
              eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
                (congrArg StacksBridge.mapObj (Limits.pullback.lift_snd _ _ _))).symm) ≪≫
            (eqToIso (hBobj _)).symm) ≪≫
          eqToIso (hBobj (Limits.pullback.lift (R.toSource.app b x)
            (R.toBase.app b x) (hS1 _ _ (eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
              (hobjOfFst x).symm) ≪≫ (R.objOf x).iso ≪≫
              eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj (hobjOfSnd x)))))) =
        eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
            (congrArg StacksBridge.mapObj (Limits.pullback.lift_fst _ _ _))) ≪≫
          eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj (hobjOfFst x).symm) ≪≫
          (R.objOf x).iso ≪≫
          eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj (hobjOfSnd x)) ≪≫
          eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
            (congrArg StacksBridge.mapObj
              (Limits.pullback.lift_snd _ _ _).symm)) := by
        apply Iso.ext
        simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
          CategoryTheory.eqToIso.inv, ← Category.assoc, eqToHom_trans, heqId,
          Category.id_comp, Category.comp_id]
        simp only [Category.assoc, eqToHom_trans, heqId, Category.comp_id]
      exact hpointObjCast x _ (Limits.pullback.lift_fst _ _ _)
        (Limits.pullback.lift_snd _ _ _) _ hi
  have hinvHom : ∀ (b : Schemeᵒᵖ) (y : (StacksBridge.isomPointwise a' b').obj b),
      toPW b (fromPW b y) = y := by
      intro b y
      obtain ⟨t₀, i⟩ := y
      have hz1 : R.toSource.app b (fromPW b ⟨t₀, i⟩) = t₀ ≫ pr1 :=
        (hpointFst ((eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀))).1
      have hz2 : R.toBase.app b (fromPW b ⟨t₀, i⟩) = t₀ ≫ pr2 :=
        (hpointFst ((eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀))).2
      have hfirst : (toPW b (fromPW b ⟨t₀, i⟩)).1 = t₀ := by
        show Limits.pullback.lift (R.toSource.app b (fromPW b ⟨t₀, i⟩))
          (R.toBase.app b (fromPW b ⟨t₀, i⟩)) _ = t₀
        apply Limits.pullback.hom_ext
        · simp only [Limits.pullback.lift_fst]
          exact hz1
        · simp only [Limits.pullback.lift_snd]
          exact hz2
      have hto2 : (toPW b (fromPW b ⟨t₀, i⟩)).2 =
          eqToIso (hAobj _) ≪≫
            (eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
                (congrArg StacksBridge.mapObj (Limits.pullback.lift_fst _ _ _))) ≪≫
              eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
                (hobjOfFst (fromPW b ⟨t₀, i⟩)).symm) ≪≫
              (R.objOf (fromPW b ⟨t₀, i⟩)).iso ≪≫
              eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
                (hobjOfSnd (fromPW b ⟨t₀, i⟩))) ≪≫
              eqToIso (congrArg (t.app ⟨b⟩).toFunctor.obj
                (congrArg StacksBridge.mapObj (Limits.pullback.lift_snd _ _ _))).symm) ≪≫
            (eqToIso (hBobj _)).symm := rfl
      obtain ⟨e⟩ := hobjPoint ⟨StacksBridge.mapObj (t₀ ≫ pr1),
        StacksBridge.mapObj (t₀ ≫ pr2),
        (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩
      have hc1 : (R.objOf (fromPW b ⟨t₀, i⟩)).fst = StacksBridge.mapObj (t₀ ≫ pr1) :=
        (hobjOfFst _).trans (congrArg StacksBridge.mapObj hz1)
      have hc2 : (R.objOf (fromPW b ⟨t₀, i⟩)).snd = StacksBridge.mapObj (t₀ ≫ pr2) :=
        (hobjOfSnd _).trans (congrArg StacksBridge.mapObj hz2)
      have hd1 : (⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
            (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩ :
            CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).fst =
          StacksBridge.mapObj (t₀ ≫ pr1) := rfl
      have hd2 : (⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
            (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩ :
            CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor).snd =
          StacksBridge.mapObj (t₀ ≫ pr2) := rfl
      have hcastHom := congrArg Iso.hom (hcastIso hc1 hc2 hd1 hd2 e)
      refine Sigma.ext hfirst ?_
      refine HEq.trans (cast_heq (congrArg (fun q =>
        (a'.app ⟨b⟩).toFunctor.obj (StacksBridge.mapObj q) ≅
          (b'.app ⟨b⟩).toFunctor.obj (StacksBridge.mapObj q)) hfirst) _).symm
        (heq_of_eq ?_)
      have hcast := hcastCongr (A := fun q => (a'.app ⟨b⟩).toFunctor.obj
          (StacksBridge.mapObj q)) (B := fun q => (b'.app ⟨b⟩).toFunctor.obj
          (StacksBridge.mapObj q)) hfirst ((toPW b (fromPW b ⟨t₀, i⟩)).2)
      rw [hcast, hto2]
      apply Iso.ext
      have key := congrArg (fun g => eqToHom (hAobj t₀) ≫ g ≫
        eqToHom (hBobj t₀).symm) hcastHom
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
        CategoryTheory.eqToIso.inv, ← Category.assoc, eqToHom_trans, heqId,
        Category.id_comp, Category.comp_id] at key ⊢
      simp only [Category.assoc, eqToHom_trans, heqId, Category.comp_id] at key ⊢
      exact key
  -- Component equalities for the two scheme-stack maps, in op-object form.
  have hσobj1 : ∀ {c : Schemeᵒᵖ} (u : c.unop ⟶ W'),
      ((schemeStackMap pr1).app ⟨c⟩).toFunctor.obj (StacksBridge.mapObj u) =
        StacksBridge.mapObj (u ≫ pr1) := by
    intro c u
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) c).injective
    simp only [HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
    rfl
  have hσobj2 : ∀ {c : Schemeᵒᵖ} (u : c.unop ⟶ W'),
      ((schemeStackMap pr2).app ⟨c⟩).toFunctor.obj (StacksBridge.mapObj u) =
        StacksBridge.mapObj (u ≫ pr2) := by
    intro c u
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) c).injective
    simp only [HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
    rfl
  have hAobj' : ∀ {c : Schemeᵒᵖ} (u : c.unop ⟶ W'),
      (((schemeStackMap pr1).vcomp f).app ⟨c⟩).toFunctor.obj (StacksBridge.mapObj u) =
        (f.app ⟨c⟩).toFunctor.obj (StacksBridge.mapObj (u ≫ pr1)) := by
    intro c u
    exact hAobj u
  have hBobj' : ∀ {c : Schemeᵒᵖ} (u : c.unop ⟶ W'),
      (((schemeStackMap pr2).vcomp t).app ⟨c⟩).toFunctor.obj (StacksBridge.mapObj u) =
        (t.app ⟨c⟩).toFunctor.obj (StacksBridge.mapObj (u ≫ pr2)) := by
    intro c u
    exact hBobj u
  -- Naturality of a transformation at an equality of domain objects.
  have hnatF : ∀ {S : Scheme.{u}}
      (α : (schemeStack S).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor)
      {Z Z' : Schemeᵒᵖ} (w : Z ⟶ Z') {s s' : (schemeStack S).toSchPseudofunctor.obj ⟨Z⟩}
      (e : s = s'),
      eqToHom (congrArg (fun o => (α.app ⟨Z'⟩).toFunctor.obj
          (((schemeStack S).toSchPseudofunctor.map w.toLoc).toFunctor.obj o)) e) ≫
        ((α.naturality w.toLoc).hom.toNatTrans).app s' =
      ((α.naturality w.toLoc).hom.toNatTrans).app s ≫
        eqToHom (congrArg (fun o => ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.obj
          ((α.app ⟨Z⟩).toFunctor.obj o))) e) := by
    intro S α Z Z' w s s' e
    cases e
    simp only [heqId, Category.id_comp, Category.comp_id]
  -- The hom component of `appCompIso` for a composite with a scheme-stack map.
  have hSqHom : ∀ {S : Scheme.{u}}
      (θ : (schemeStack S).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor)
      (pr : W' ⟶ S) {Z Z' : Schemeᵒᵖ} (w : Z ⟶ Z') (s : Z.unop ⟶ W')
      (hobj : ∀ {c : Schemeᵒᵖ} (u : c.unop ⟶ W'),
        ((schemeStackMap pr).app ⟨c⟩).toFunctor.obj (StacksBridge.mapObj u) =
          StacksBridge.mapObj (u ≫ pr))
      (hobj' : ∀ {c : Schemeᵒᵖ} (u : c.unop ⟶ W'),
        (((schemeStackMap pr).vcomp θ).app ⟨c⟩).toFunctor.obj (StacksBridge.mapObj u) =
          (θ.app ⟨c⟩).toFunctor.obj (StacksBridge.mapObj (u ≫ pr))),
      eqToHom (hobj' (w.unop ≫ s)).symm ≫
          (StacksBridge.appCompIso ((schemeStackMap pr).vcomp θ) w.unop s).hom =
        eqToHom (congrArg (θ.app ⟨Z'⟩).toFunctor.obj
            (congrArg StacksBridge.mapObj (Category.assoc w.unop s pr))) ≫
          (StacksBridge.appCompIso θ w.unop (s ≫ pr)).hom ≫
          ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map (eqToHom (hobj' s).symm)) := by
    intro S θ pr Z Z' w s hobj hobj'
    have hσeq : (((schemeStack W').toSchPseudofunctor.map w.toLoc ≫
          (schemeStackMap pr).app ⟨Z'⟩).toFunctor.obj (StacksBridge.mapObj s)) =
        ((((schemeStackMap pr).app ⟨Z⟩) ≫
          (schemeStack S).toSchPseudofunctor.map w.toLoc).toFunctor.obj
          (StacksBridge.mapObj s)) :=
      ((congrArg ((schemeStackMap pr).app ⟨Z'⟩).toFunctor.obj
          (StacksBridge.schemeStack_map_toLoc_mapObj w s)).trans
        ((hobj (w.unop ≫ s)).trans ((congrArg StacksBridge.mapObj
          (Category.assoc w.unop s pr)).trans
          ((StacksBridge.schemeStack_map_toLoc_mapObj w (s ≫ pr)).symm.trans
            (congrArg (((schemeStack S).toSchPseudofunctor.map w.toLoc).toFunctor.obj)
              (hobj s).symm)))))
    have hσcomp : ((schemeStackMap pr).naturality w.toLoc).hom.toNatTrans.app
        (StacksBridge.mapObj s) = eqToHom hσeq := Discrete.hom_eq
    have hvcomp : (((schemeStackMap pr).vcomp θ).naturality w.toLoc).hom.toNatTrans.app
          (StacksBridge.mapObj s) =
        (θ.app ⟨Z'⟩).toFunctor.map
            (((schemeStackMap pr).naturality w.toLoc).hom.toNatTrans.app
              (StacksBridge.mapObj s)) ≫
          ((θ.naturality w.toLoc).hom.toNatTrans).app
            (((schemeStackMap pr).app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj s)) := by
      change (𝟙 _ ≫ (θ.app ⟨Z'⟩).toFunctor.map
            (((schemeStackMap pr).naturality w.toLoc).hom.toNatTrans.app
              (StacksBridge.mapObj s)) ≫
          𝟙 _ ≫ ((θ.naturality w.toLoc).hom.toNatTrans).app
            (((schemeStackMap pr).app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj s)) ≫ 𝟙 _) = _
      simp only [Category.id_comp, Category.comp_id]
    have hfcomp : ((θ.naturality w.toLoc).hom.toNatTrans).app
          (((schemeStackMap pr).app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj s)) =
        eqToHom (congrArg (fun o => (θ.app ⟨Z'⟩).toFunctor.obj
            (((schemeStack S).toSchPseudofunctor.map w.toLoc).toFunctor.obj o)) (hobj s)) ≫
          ((θ.naturality w.toLoc).hom.toNatTrans).app (StacksBridge.mapObj (s ≫ pr)) ≫
          eqToHom (congrArg (fun o => ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.obj
            ((θ.app ⟨Z⟩).toFunctor.obj o))) (hobj s)).symm := by
      have hnat' : eqToHom (congrArg (fun o => (θ.app ⟨Z'⟩).toFunctor.obj
              (((schemeStack S).toSchPseudofunctor.map w.toLoc).toFunctor.obj o)) (hobj s)) ≫
            ((θ.naturality w.toLoc).hom.toNatTrans).app (StacksBridge.mapObj (s ≫ pr)) =
          ((θ.naturality w.toLoc).hom.toNatTrans).app
              (((schemeStackMap pr).app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj s)) ≫
            eqToHom (congrArg (fun o => ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.obj
              ((θ.app ⟨Z⟩).toFunctor.obj o))) (hobj s)) :=
        hnatF θ w (hobj s)
      calc ((θ.naturality w.toLoc).hom.toNatTrans).app
            (((schemeStackMap pr).app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj s))
          = (((θ.naturality w.toLoc).hom.toNatTrans).app
              (((schemeStackMap pr).app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj s)) ≫
              eqToHom (congrArg (fun o =>
                ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.obj
                  ((θ.app ⟨Z⟩).toFunctor.obj o))) (hobj s))) ≫
              eqToHom (congrArg (fun o =>
                ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.obj
                  ((θ.app ⟨Z⟩).toFunctor.obj o))) (hobj s)).symm := by
            simp only [Category.assoc, eqToHom_trans, heqId, Category.comp_id]
        _ = eqToHom (congrArg (fun o => (θ.app ⟨Z'⟩).toFunctor.obj
              (((schemeStack S).toSchPseudofunctor.map w.toLoc).toFunctor.obj o)) (hobj s)) ≫
              ((θ.naturality w.toLoc).hom.toNatTrans).app (StacksBridge.mapObj (s ≫ pr)) ≫
              eqToHom (congrArg (fun o =>
                ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.obj
                  ((θ.app ⟨Z⟩).toFunctor.obj o))) (hobj s)).symm := by
            simp only [← Category.assoc, ← hnat']
    have hθmap : (θ.app ⟨Z'⟩).toFunctor.map
          (((schemeStackMap pr).naturality w.toLoc).hom.toNatTrans.app
            (StacksBridge.mapObj s)) =
        eqToHom (congrArg (θ.app ⟨Z'⟩).toFunctor.obj hσeq) := by
      rw [hσcomp, eqToHom_map]
    have hσeq_unfolded : (((schemeStackMap pr).vcomp θ).app ⟨Z'⟩).toFunctor.obj
          (StacksBridge.mapObj (w.unop ≫ s)) =
        (((schemeStack S).toSchPseudofunctor.map w.toLoc ≫ θ.app ⟨Z'⟩).toFunctor.obj
          (((schemeStackMap pr).app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj s))) :=
      (hobj' (w.unop ≫ s)).trans ((congrArg (θ.app ⟨Z'⟩).toFunctor.obj
          (congrArg StacksBridge.mapObj (Category.assoc w.unop s pr))).trans
        ((congrArg (θ.app ⟨Z'⟩).toFunctor.obj
            (StacksBridge.schemeStack_map_toLoc_mapObj w (s ≫ pr)).symm).trans
          (congrArg (fun o => (θ.app ⟨Z'⟩).toFunctor.obj
              (((schemeStack S).toSchPseudofunctor.map w.toLoc).toFunctor.obj o))
            (hobj s).symm)))
    have hbridge_dom : (((schemeStackMap pr).vcomp θ).app ⟨Z'⟩).toFunctor.obj
          (StacksBridge.mapObj (w.unop ≫ s)) =
        (θ.app ⟨Z'⟩).toFunctor.obj
          (((schemeStack W').toSchPseudofunctor.map w.toLoc ≫
            (schemeStackMap pr).app ⟨Z'⟩).toFunctor.obj (StacksBridge.mapObj s)) :=
      congrArg (θ.app ⟨Z'⟩).toFunctor.obj
        (congrArg ((schemeStackMap pr).app ⟨Z'⟩).toFunctor.obj
          (StacksBridge.schemeStack_map_toLoc_mapObj w s).symm)
    have hbridge_cod : (θ.app ⟨Z'⟩).toFunctor.obj
          ((((schemeStackMap pr).app ⟨Z⟩) ≫
            (schemeStack S).toSchPseudofunctor.map w.toLoc).toFunctor.obj
            (StacksBridge.mapObj s)) =
        (((schemeStack S).toSchPseudofunctor.map w.toLoc ≫ θ.app ⟨Z'⟩).toFunctor.obj
          (((schemeStackMap pr).app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj s))) :=
      Eq.refl _
    let hθE : (((schemeStackMap pr).vcomp θ).app ⟨Z'⟩).toFunctor.obj
          (StacksBridge.mapObj (w.unop ≫ s)) ⟶
        (((schemeStack S).toSchPseudofunctor.map w.toLoc ≫ θ.app ⟨Z'⟩).toFunctor.obj
          (((schemeStackMap pr).app ⟨Z⟩).toFunctor.obj (StacksBridge.mapObj s))) :=
      eqToHom hσeq_unfolded
    have hbridge_eq : eqToHom (congrArg (θ.app ⟨Z'⟩).toFunctor.obj hσeq) =
        eqToHom hbridge_dom.symm ≫ hθE ≫ eqToHom hbridge_cod.symm := by
      show eqToHom (congrArg (θ.app ⟨Z'⟩).toFunctor.obj hσeq) =
        eqToHom hbridge_dom.symm ≫ eqToHom hσeq_unfolded ≫ eqToHom hbridge_cod.symm
      rw [eqToHom_trans, eqToHom_trans]
    rw [StacksBridge.appCompIso_hom]
    erw [hvcomp, hθmap, hbridge_eq, hfcomp, StacksBridge.appCompIso_hom, eqToHom_map]
    simp only [← Category.assoc, eqToHom_trans, hθE]
    erw [← Category.assoc, ← Category.assoc, ← Category.assoc, eqToHom_trans]
    erw [eqToHom_trans]; rfl
  let invT : StacksBridge.isomPointwise a' b' ⟶ R.space :=
    { app := fun b => TypeCat.ofHom (fromPW b)
      naturality := by
        intro c₁ c₂ w
        refine ConcreteCategory.ext_apply fun ⟨t₀, i⟩ => ?_
        have hSqA := hSqHom f pr1 w t₀ hσobj1 hAobj'
        have hSqBhom := hSqHom t pr2 w t₀ hσobj2 hBobj'
        have happB'hom : (StacksBridge.appCompIso b' w.unop t₀).hom =
            eqToHom (hBobj (w.unop ≫ t₀)) ≫
              eqToHom (congrArg (t.app ⟨c₂⟩).toFunctor.obj
                (congrArg StacksBridge.mapObj (Category.assoc w.unop t₀ pr2))) ≫
              (StacksBridge.appCompIso t w.unop (t₀ ≫ pr2)).hom ≫
              ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                (eqToHom (hBobj t₀).symm)) := by
          calc (StacksBridge.appCompIso b' w.unop t₀).hom
              = eqToHom (hBobj (w.unop ≫ t₀)) ≫
                  (eqToHom (hBobj (w.unop ≫ t₀)).symm ≫
                    (StacksBridge.appCompIso b' w.unop t₀).hom) := by
                simp only [← Category.assoc, eqToHom_trans, heqId, Category.id_comp]
            _ = eqToHom (hBobj (w.unop ≫ t₀)) ≫
                  (eqToHom (congrArg (t.app ⟨c₂⟩).toFunctor.obj
                      (congrArg StacksBridge.mapObj (Category.assoc w.unop t₀ pr2))) ≫
                    (StacksBridge.appCompIso t w.unop (t₀ ≫ pr2)).hom ≫
                    ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                      (eqToHom (hBobj t₀).symm))) :=
                congrArg _ hSqBhom
            _ = eqToHom (hBobj (w.unop ≫ t₀)) ≫
                  eqToHom (congrArg (t.app ⟨c₂⟩).toFunctor.obj
                    (congrArg StacksBridge.mapObj (Category.assoc w.unop t₀ pr2))) ≫
                  (StacksBridge.appCompIso t w.unop (t₀ ≫ pr2)).hom ≫
                  ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                    (eqToHom (hBobj t₀).symm)) := by
                simp only [Category.assoc]
        have happB'inv : (StacksBridge.appCompIso b' w.unop t₀).inv =
            ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map (eqToHom (hBobj t₀))) ≫
              (StacksBridge.appCompIso t w.unop (t₀ ≫ pr2)).inv ≫
              eqToHom (congrArg (t.app ⟨c₂⟩).toFunctor.obj
                (congrArg StacksBridge.mapObj (Category.assoc w.unop t₀ pr2))).symm ≫
              eqToHom (hBobj (w.unop ≫ t₀)).symm := by
          have happB'iso : StacksBridge.appCompIso b' w.unop t₀ =
              eqToIso (hBobj (w.unop ≫ t₀)) ≪≫
                eqToIso (congrArg (t.app ⟨c₂⟩).toFunctor.obj
                  (congrArg StacksBridge.mapObj (Category.assoc w.unop t₀ pr2))) ≪≫
                StacksBridge.appCompIso t w.unop (t₀ ≫ pr2) ≪≫
                ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.mapIso
                  (eqToIso (hBobj t₀).symm)) := by
            apply Iso.ext
            simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
              CategoryTheory.eqToIso.inv, CategoryTheory.Functor.mapIso_hom,
              eqToHom_map] at happB'hom ⊢
            exact happB'hom
          have hinv := congrArg Iso.inv happB'iso
          simp only [Iso.trans_inv, Iso.symm_inv, CategoryTheory.eqToIso.inv,
            CategoryTheory.eqToIso.hom, CategoryTheory.Functor.mapIso_inv,
            eqToHom_map] at hinv
          rw [eqToHom_map]
          simp only [Category.assoc] at hinv
          exact hinv
        have hSqB : ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map
              (eqToHom (hBobj t₀))) ≫
              (StacksBridge.appCompIso t w.unop (t₀ ≫ pr2)).inv =
            (StacksBridge.appCompIso b' w.unop t₀).inv ≫ eqToHom (hBobj (w.unop ≫ t₀)) ≫
              eqToHom (congrArg (t.app ⟨c₂⟩).toFunctor.obj
                (congrArg StacksBridge.mapObj (Category.assoc w.unop t₀ pr2))) := by
          rw [happB'inv]
          simp only [eqToHom_map, Category.assoc, eqToHom_trans, heqId, Category.comp_id]
        show R.pointOf ⟨StacksBridge.mapObj ((w.unop ≫ t₀) ≫ pr1),
            StacksBridge.mapObj ((w.unop ≫ t₀) ≫ pr2),
            (eqToIso (hAobj (w.unop ≫ t₀))).symm ≪≫ StacksBridge.transpIso w.unop i ≪≫
              eqToIso (hBobj (w.unop ≫ t₀))⟩ =
          R.space.map w (R.pointOf ⟨StacksBridge.mapObj (t₀ ≫ pr1),
            StacksBridge.mapObj (t₀ ≫ pr2),
            (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩)
        rw [← R.pointOf_restrict]
        have hf : StacksBridge.mapObj ((w.unop ≫ t₀) ≫ pr1) =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t w).obj
              ⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
                (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩).fst :=
          (congrArg StacksBridge.mapObj (Category.assoc w.unop t₀ pr1)).trans
            ((StacksBridge.schemeStack_map_toLoc_mapObj w (t₀ ≫ pr1)).symm.trans
              (TauCeti.Stack.twoFiberProduct.map_obj_fst.{u + 1, u} f t w
                ⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
                  (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩).symm)
        have hs : StacksBridge.mapObj ((w.unop ≫ t₀) ≫ pr2) =
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t w).obj
              ⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
                (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩).snd :=
          (congrArg StacksBridge.mapObj (Category.assoc w.unop t₀ pr2)).trans
            ((StacksBridge.schemeStack_map_toLoc_mapObj w (t₀ ≫ pr2)).symm.trans
              (TauCeti.Stack.twoFiberProduct.map_obj_snd.{u + 1, u} f t w
                ⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
                  (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩).symm)
        refine (R.pointOf_eq_iff).mpr ⟨CategoricalPullback.mkIso (eqToIso hf)
          (eqToIso hs) ?_⟩
        erw [show ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t w).obj
              ⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
                (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩).iso =
            TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u} f t w
              ⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
                (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩ from rfl,
          eqToHom_map, eqToHom_map]
        simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom, StacksBridge.transpIso_hom,
          Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
          CategoryTheory.eqToIso.inv, CategoryTheory.Functor.map_comp, Category.assoc]
        have hSqBnat : ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map
              (eqToHom (hBobj t₀))) ≫
              ((t.naturality w.toLoc).inv.toNatTrans).app
                (StacksBridge.mapObj (t₀ ≫ pr2)) =
            (StacksBridge.appCompIso b' w.unop t₀).inv ≫ eqToHom (hBobj (w.unop ≫ t₀)) ≫
              eqToHom (congrArg (t.app ⟨c₂⟩).toFunctor.obj
                (congrArg StacksBridge.mapObj (Category.assoc w.unop t₀ pr2))) ≫
              eqToHom (show (((schemeStack T).toSchPseudofunctor.map w.unop.op.toLoc ≫
                    t.app ⟨c₂⟩).toFunctor.obj (StacksBridge.mapObj (t₀ ≫ pr2))) =
                  ((t.app ⟨c₂⟩).toFunctor.obj
                    (StacksBridge.mapObj (w.unop ≫ (t₀ ≫ pr2)))) from
                (congrArg (fun F : (schemeStack T).toSchPseudofunctor.obj ⟨c₁⟩ ⥤
                    X.X.toSchPseudofunctor.obj ⟨c₂⟩ =>
                    F.obj (StacksBridge.mapObj (t₀ ≫ pr2)))
                  (CategoryTheory.Cat.Hom.comp_toFunctor _ _)).trans
                ((CategoryTheory.Functor.comp_obj _ _ _).trans
                  (congrArg ((t.app ⟨c₂⟩).toFunctor.obj)
                    (StacksBridge.schemeStack_map_toLoc_mapObj w.unop.op
                      (t₀ ≫ pr2))))).symm := by
          have h := congrArg (fun g => g ≫ eqToHom (show
            (((schemeStack T).toSchPseudofunctor.map w.unop.op.toLoc ≫ t.app ⟨c₂⟩).toFunctor.obj
                (StacksBridge.mapObj (t₀ ≫ pr2))) =
              ((t.app ⟨c₂⟩).toFunctor.obj (StacksBridge.mapObj (w.unop ≫ (t₀ ≫ pr2)))) from
            (congrArg (fun F : (schemeStack T).toSchPseudofunctor.obj ⟨c₁⟩ ⥤
                X.X.toSchPseudofunctor.obj ⟨c₂⟩ =>
                F.obj (StacksBridge.mapObj (t₀ ≫ pr2)))
              (CategoryTheory.Cat.Hom.comp_toFunctor _ _)).trans
            ((CategoryTheory.Functor.comp_obj _ _ _).trans
              (congrArg ((t.app ⟨c₂⟩).toFunctor.obj)
                (StacksBridge.schemeStack_map_toLoc_mapObj w.unop.op (t₀ ≫ pr2))))).symm) hSqB
          rw [StacksBridge.appCompIso_inv] at h
          simp only [Category.assoc, eqToHom_trans, heqId, Category.comp_id] at h ⊢
          exact h
        have hnatF : ((f.naturality w.toLoc).hom.toNatTrans).app
              (StacksBridge.mapObj (t₀ ≫ pr1)) =
            eqToHom (congrArg (f.app ⟨c₂⟩).toFunctor.obj
                (StacksBridge.schemeStack_map_toLoc_mapObj w.unop.op (t₀ ≫ pr1))) ≫
              (StacksBridge.appCompIso f w.unop (t₀ ≫ pr1)).hom := by
          rw [StacksBridge.appCompIso_hom]; simp only [← Category.assoc, eqToHom_trans, heqId, Category.id_comp]; rfl
        rw [hnatF]
        erw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc,
          ← Category.assoc]
        erw [eqToHom_trans]
        have h1 := congrArg (fun g => g ≫
          ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map i.hom ≫
            ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map (eqToHom (hBobj t₀))) ≫
            ((t.naturality w.toLoc).inv.toNatTrans).app
              (StacksBridge.mapObj (t₀ ≫ pr2)))) hSqA
        have h2 := congrArg (fun g => (eqToHom (hAobj (w.unop ≫ t₀)).symm ≫
          (StacksBridge.appCompIso ((schemeStackMap pr1).vcomp f) w.unop t₀).hom ≫
          ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map i.hom)) ≫ g) hSqBnat
        simp only [Category.assoc, eqToHom_trans] at h1 h2 ⊢
        have step1 : (((eqToHom ((congrArg (f.app ⟨c₂⟩).toFunctor.obj
                  ((congrArg StacksBridge.mapObj (Category.assoc w.unop t₀ pr1)).trans
                    ((StacksBridge.schemeStack_map_toLoc_mapObj w (t₀ ≫ pr1)).symm.trans
                      (TauCeti.Stack.twoFiberProduct.map_obj_fst.{u + 1, u} f t w
                        ⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
                          (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩).symm))).trans
                (congrArg (f.app ⟨c₂⟩).toFunctor.obj
                  (StacksBridge.schemeStack_map_toLoc_mapObj w.unop.op (t₀ ≫ pr1)))) ≫
              (StacksBridge.appCompIso f w.unop (t₀ ≫ pr1)).hom ≫
              ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                (eqToHom (hAobj t₀).symm)) ≫
              ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map i.hom) ≫
              ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                (eqToHom (hBobj t₀))))) ≫
            ((t.naturality w.toLoc).inv.toNatTrans).app
              (StacksBridge.mapObj (t₀ ≫ pr2))) =
          eqToHom (congrArg (f.app ⟨c₂⟩).toFunctor.obj
              (congrArg StacksBridge.mapObj (Category.assoc w.unop t₀ pr1))) ≫
            ((StacksBridge.appCompIso f w.unop (t₀ ≫ pr1)).hom ≫
              ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                (eqToHom (hAobj t₀).symm)) ≫
              ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map i.hom) ≫
              ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                (eqToHom (hBobj t₀))) ≫
              ((t.naturality w.toLoc).inv.toNatTrans).app
                (StacksBridge.mapObj (t₀ ≫ pr2))) := by
                simp only [← Category.assoc]
        have step2 :           eqToHom (congrArg (f.app ⟨c₂⟩).toFunctor.obj
              (congrArg StacksBridge.mapObj (Category.assoc w.unop t₀ pr1))) ≫
            ((StacksBridge.appCompIso f w.unop (t₀ ≫ pr1)).hom ≫
              ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                (eqToHom (hAobj t₀).symm)) ≫
              ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map i.hom) ≫
              ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map
                (eqToHom (hBobj t₀))) ≫
              ((t.naturality w.toLoc).inv.toNatTrans).app
                (StacksBridge.mapObj (t₀ ≫ pr2))) =
            eqToHom (hAobj (w.unop ≫ t₀)).symm ≫
                ((StacksBridge.appCompIso ((schemeStackMap pr1).vcomp f) w.unop t₀).hom ≫
                  ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map i.hom) ≫
                  ((StacksBridge.appCompIso b' w.unop t₀).inv ≫
                    eqToHom ((hBobj (w.unop ≫ t₀)).trans
                        ((congrArg (t.app ⟨c₂⟩).toFunctor.obj
                          (congrArg StacksBridge.mapObj
                            (Category.assoc w.unop t₀ pr2))).trans
                      (show (((schemeStack T).toSchPseudofunctor.map w.unop.op.toLoc ≫
                              t.app ⟨c₂⟩).toFunctor.obj
                            (StacksBridge.mapObj (t₀ ≫ pr2))) =
                          ((t.app ⟨c₂⟩).toFunctor.obj
                            (StacksBridge.mapObj (w.unop ≫ (t₀ ≫ pr2)))) from
                        (congrArg (fun F : (schemeStack T).toSchPseudofunctor.obj ⟨c₁⟩ ⥤
                            X.X.toSchPseudofunctor.obj ⟨c₂⟩ =>
                            F.obj (StacksBridge.mapObj (t₀ ≫ pr2)))
                          (CategoryTheory.Cat.Hom.comp_toFunctor _ _)).trans
                        ((CategoryTheory.Functor.comp_obj _ _ _).trans
                          (congrArg ((t.app ⟨c₂⟩).toFunctor.obj)
                            (StacksBridge.schemeStack_map_toLoc_mapObj w.unop.op
                              (t₀ ≫ pr2))))).symm)))) :=
              h1.symm.trans h2
        have step3 :           eqToHom (hAobj (w.unop ≫ t₀)).symm ≫
                ((StacksBridge.appCompIso ((schemeStackMap pr1).vcomp f) w.unop t₀).hom ≫
                  ((X.X.toSchPseudofunctor.map w.toLoc).toFunctor.map i.hom) ≫
                  ((StacksBridge.appCompIso b' w.unop t₀).inv ≫
                    eqToHom ((hBobj (w.unop ≫ t₀)).trans
                        ((congrArg (t.app ⟨c₂⟩).toFunctor.obj
                          (congrArg StacksBridge.mapObj
                            (Category.assoc w.unop t₀ pr2))).trans
                      (show (((schemeStack T).toSchPseudofunctor.map w.unop.op.toLoc ≫
                              t.app ⟨c₂⟩).toFunctor.obj
                            (StacksBridge.mapObj (t₀ ≫ pr2))) =
                          ((t.app ⟨c₂⟩).toFunctor.obj
                            (StacksBridge.mapObj (w.unop ≫ (t₀ ≫ pr2)))) from
                        (congrArg (fun F : (schemeStack T).toSchPseudofunctor.obj ⟨c₁⟩ ⥤
                            X.X.toSchPseudofunctor.obj ⟨c₂⟩ =>
                            F.obj (StacksBridge.mapObj (t₀ ≫ pr2)))
                          (CategoryTheory.Cat.Hom.comp_toFunctor _ _)).trans
                        ((CategoryTheory.Functor.comp_obj _ _ _).trans
                          (congrArg ((t.app ⟨c₂⟩).toFunctor.obj)
                            (StacksBridge.schemeStack_map_toLoc_mapObj w.unop.op
                              (t₀ ≫ pr2))))).symm)))) =
            ((eqToHom (hAobj (w.unop ≫ t₀)).symm ≫
                (StacksBridge.appCompIso a' w.unop t₀).hom ≫
                ((X.X.toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.map i.hom) ≫
                (StacksBridge.appCompIso b' w.unop t₀).inv) ≫
              eqToHom ((hBobj (w.unop ≫ t₀)).trans
                (congrArg (t.app ⟨c₂⟩).toFunctor.obj
                  ((congrArg StacksBridge.mapObj (Category.assoc w.unop t₀ pr2)).trans
                    ((StacksBridge.schemeStack_map_toLoc_mapObj w (t₀ ≫ pr2)).symm.trans
                      (TauCeti.Stack.twoFiberProduct.map_obj_snd.{u + 1, u} f t w
                        ⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
                          (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩).symm))))) := by
                        simp only [← Category.assoc]
                        rfl
        erw [step1]
        erw [step2]
        erw [step3]
        simp only [Category.assoc] <;> first
          | rfl
          | exact (StacksBridge.schemeStack_map_toLoc_mapObj w (t₀ ≫ pr1)).symm.trans
              (TauCeti.Stack.twoFiberProduct.map_obj_fst.{u + 1, u} f t w
                ⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
                  (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩).symm
          | exact (StacksBridge.schemeStack_map_toLoc_mapObj w (t₀ ≫ pr2)).symm.trans
              (TauCeti.Stack.twoFiberProduct.map_obj_snd.{u + 1, u} f t w
                ⟨StacksBridge.mapObj (t₀ ≫ pr1), StacksBridge.mapObj (t₀ ≫ pr2),
                  (eqToIso (hAobj t₀)).symm ≪≫ i ≪≫ eqToIso (hBobj t₀)⟩).symm
        exact hf }
  let homT : R.space ⟶ StacksBridge.isomPointwise a' b' :=
    { app := fun b => TypeCat.ofHom (toPW b)
      naturality := by
        intro c₁ c₂ w
        refine ConcreteCategory.ext_apply fun x => ?_
        show toPW c₂ (R.space.map w x) =
          (StacksBridge.isomPointwise a' b').map w (toPW c₁ x)
        have h1 : fromPW c₂ ((StacksBridge.isomPointwise a' b').map w (toPW c₁ x)) =
            R.space.map w x := by
          have h2 := ConcreteCategory.congr_hom (invT.naturality w) (toPW c₁ x)
          simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h2
          rw [show invT.app c₁ (toPW c₁ x) = x from hhomInv c₁ x] at h2
          exact h2
        calc toPW c₂ (R.space.map w x)
            = toPW c₂ (fromPW c₂ ((StacksBridge.isomPointwise a' b').map w (toPW c₁ x))) :=
              congrArg _ h1.symm
          _ = (StacksBridge.isomPointwise a' b').map w (toPW c₁ x) :=
              hinvHom c₂ _ }
  let isoB : R.space ≅ StacksBridge.isomPointwise a' b' :=
    ⟨homT, invT, by ext b x; exact hhomInv b x,
      by
        apply CategoryTheory.NatTrans.ext
        funext b
        apply ConcreteCategory.hom_ext
        intro y
        exact hinvHom b y⟩
  refine ⟨R, isoB, ?_, ?_⟩
  · apply CategoryTheory.NatTrans.ext
    funext b
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨t, i⟩ := y
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [StacksBridge.isomPointwiseToBase_app a' b' b ⟨t, i⟩]
    have hinvApp : isoB.inv.app b ⟨t, i⟩ = fromPW b ⟨t, i⟩ := rfl
    rw [hinvApp]
    show R.toBase.app b (fromPW b ⟨t, i⟩) = t ≫ pr2
    exact (hpointFst _).2
  · apply CategoryTheory.NatTrans.ext
    funext b
    apply ConcreteCategory.hom_ext
    intro y
    obtain ⟨t, i⟩ := y
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
    rw [StacksBridge.isomPointwiseToBase_app a' b' b ⟨t, i⟩]
    have hinvApp : isoB.inv.app b ⟨t, i⟩ = fromPW b ⟨t, i⟩ := rfl
    rw [hinvApp]
    show R.toSource.app b (fromPW b ⟨t, i⟩) = t ≫ pr1
    exact (hpointFst _).1

end HodgeAtoms.Stack
