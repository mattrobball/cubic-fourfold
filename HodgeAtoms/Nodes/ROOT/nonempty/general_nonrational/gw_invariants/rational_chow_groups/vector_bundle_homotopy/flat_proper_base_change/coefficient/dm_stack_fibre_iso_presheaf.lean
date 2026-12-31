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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Step of `dm_stack_fibre_scheme_rep`: a representation of the 2-fibre
product of a morphism from a scheme and a field point over a Deligne-Mumford
stack over a field is isomorphic, compatibly with the two projections, to
the pointwise isomorphism presheaf of the two composites to the stack over
the relative product of the source scheme and the field spectrum over the
field. Generalisation of `flat_proper_atlas_fibre_iso_presheaf` from an
integral closed substack to the ambient Deligne-Mumford stack. -/
@[blueprint "dm_stack_fibre_iso_presheaf"]
theorem dmStackFibreIsoPresheaf {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hDM : IsDeligneMumford Z.X)
    (U : Scheme.{u})
    (f : StackInGroupoids.Hom (schemeStack U) Z.X)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Z.X) :
    ∃ (R : SpaceRep f rV)
      (isoB : R.space ≅ StacksBridge.isomPointwise
        ((schemeStackMap (Limits.pullback.fst
            (Z.str ((f.app (.mk (op U))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 U))))
            (Z.str ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F)))))))).vcomp f)
        ((schemeStackMap (Limits.pullback.snd
            (Z.str ((f.app (.mk (op U))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 U))))
            (Z.str ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F)))))))).vcomp rV)),
      isoB.inv ≫ R.toBase =
        StacksBridge.isomPointwiseToBase _ _ ≫
          yoneda.map (Limits.pullback.snd
            (Z.str ((f.app (.mk (op U))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 U))))
            (Z.str ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F))))))) ∧
      isoB.inv ≫ R.toSource =
        StacksBridge.isomPointwiseToBase _ _ ≫
          yoneda.map (Limits.pullback.fst
            (Z.str ((f.app (.mk (op U))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 U))))
            (Z.str ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F))))))) := by
  have hrep := scheme_to_DMStack_representable hDM U f
  obtain ⟨-, -, hRexists⟩ := hrep
  obtain ⟨R, -⟩ := hRexists (Spec (CommRingCat.of F)) rV
  let φ : U ⟶ Spec (CommRingCat.of K) :=
    Z.str ((f.app (.mk (op U))).toFunctor.obj (StacksBridge.mapObj (𝟙 U)))
  let ψ : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of K) :=
    Z.str ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
      (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F)))))
  let W' : Scheme.{u} := Limits.pullback φ ψ
  let pr1 : W' ⟶ U := Limits.pullback.fst φ ψ
  let pr2 : W' ⟶ Spec (CommRingCat.of F) := Limits.pullback.snd φ ψ
  let a' : StackInGroupoids.Hom (schemeStack W') Z.X :=
    (schemeStackMap pr1).vcomp f
  let b' : StackInGroupoids.Hom (schemeStack W') Z.X :=
    (schemeStackMap pr2).vcomp rV
  -- The structure map is invariant under isomorphism in a fibre.
  have hstrIso : ∀ {T : Scheme.{u}} {x y : Z.X.toSchPseudofunctor.obj (.mk (op T))},
      (x ≅ y) → Z.str x = Z.str y := by
    intro T x y e
    exact hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
      (((Z.toBase.app (.mk (op T))).toFunctor).mapIso e).hom
  -- The structure map of a restricted object is the composite with the structure map.
  have hstrMap : ∀ {S T : Scheme.{u}} (u : T ⟶ S)
      (y : Z.X.toSchPseudofunctor.obj (.mk (op S))),
      Z.str (((Z.X.toSchPseudofunctor).map u.op.toLoc).toFunctor.obj y) = u ≫ Z.str y := by
    intro S T u y
    have e := (Cat.Hom.toNatIso (Z.toBase.naturality u.op.toLoc)).app y
    calc Z.str (((Z.X.toSchPseudofunctor).map u.op.toLoc).toFunctor.obj y)
        = pt (yoneda.obj (Spec (CommRingCat.of K)))
            ((((schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor).map
              u.op.toLoc).toFunctor.obj ((Z.toBase.app (.mk (op S))).toFunctor.obj y)) :=
          hom_eq _ e.hom
      _ = (yoneda.obj (Spec (CommRingCat.of K))).map u.op
            (pt (yoneda.obj (Spec (CommRingCat.of K)))
              ((Z.toBase.app (.mk (op S))).toFunctor.obj y)) := pt_map _ u _
      _ = u ≫ Z.str y := rfl
  -- The structure map of the value of `f` at `u` is `u ≫ φ`, and similarly for `rV`.
  have hstrF : ∀ {b : Scheme.{u}} (u : b ⟶ U),
      Z.str ((f.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u)) = u ≫ φ := by
    intro b u
    have e := StacksBridge.appCompIso f u (𝟙 U)
    simp only [Category.comp_id] at e
    calc Z.str ((f.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u))
        = Z.str (((Z.X.toSchPseudofunctor).map u.op.toLoc).toFunctor.obj
            ((f.app (.mk (op U))).toFunctor.obj (StacksBridge.mapObj (𝟙 U)))) := hstrIso e
      _ = u ≫ Z.str ((f.app (.mk (op U))).toFunctor.obj (StacksBridge.mapObj (𝟙 U))) :=
          hstrMap u _
      _ = u ≫ φ := rfl
  have hstrR : ∀ {b : Scheme.{u}} (s : b ⟶ Spec (CommRingCat.of F)),
      Z.str ((rV.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s)) = s ≫ ψ := by
    intro b s
    have e := StacksBridge.appCompIso rV s (𝟙 (Spec (CommRingCat.of F)))
    simp only [Category.comp_id] at e
    calc Z.str ((rV.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s))
        = Z.str (((Z.X.toSchPseudofunctor).map s.op.toLoc).toFunctor.obj
            ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F)))))) := hstrIso e
      _ = s ≫ Z.str ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
            (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F))))) := hstrMap s _
      _ = s ≫ ψ := rfl
  -- An isomorphism in `V` between values of `f` and `rV` forces the structure maps to agree.
  have hS1 : ∀ {b : Scheme.{u}} (u : b ⟶ U) (s : b ⟶ Spec (CommRingCat.of F)),
      ((f.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u) ≅
        (rV.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s)) → u ≫ φ = s ≫ ψ := by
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
  have hBobj : ∀ {b : Scheme.{u}} (t : b ⟶ W'),
      (b'.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj t) =
        (rV.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj (t ≫ pr2)) := by
    intro b t
    have hst : ((schemeStackMap pr2).app (.mk (op b))).toFunctor.obj
        (StacksBridge.mapObj t) = StacksBridge.mapObj (t ≫ pr2) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (Spec (CommRingCat.of F))) (op b)).injective
      simp only [HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
      rfl
    exact congrArg (rV.app (.mk (op b))).toFunctor.obj hst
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
      (P := yoneda.obj (Spec (CommRingCat.of F))) b).injective
    rw [StacksBridge.mapObj_eq]
    exact (R.toBase_app b x).symm
  have hobjPoint : ∀ {b : Schemeᵒᵖ}
      (c : CategoricalPullback (f.app ⟨b⟩).toFunctor (rV.app ⟨b⟩).toFunctor),
      Nonempty (R.objOf (R.pointOf c) ≅ c) := by
    intro b c
    haveI := R.isEquivalence b
    exact ⟨(R.equiv b).asEquivalence.counitIso.app c⟩
  have hpointFst : ∀ {b : Schemeᵒᵖ} {uu : b.unop ⟶ U}
      {ss : b.unop ⟶ Spec (CommRingCat.of F)}
      (i : (f.app ⟨b⟩).toFunctor.obj (StacksBridge.mapObj uu) ≅
        (rV.app ⟨b⟩).toFunctor.obj (StacksBridge.mapObj ss)),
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
      {α : (schemeStack S₁).toSchPseudofunctor.StrongTrans Z.X.toSchPseudofunctor}
      {β : (schemeStack S₂).toSchPseudofunctor.StrongTrans Z.X.toSchPseudofunctor}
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
          eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj (hobjOfSnd x)))),
      eqToIso (hAobj _) ≪≫
        (eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
            (congrArg StacksBridge.mapObj (Limits.pullback.lift_fst _ _ _))) ≪≫
          eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj (hobjOfFst x).symm) ≪≫
          (R.objOf x).iso ≪≫
          eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj (hobjOfSnd x)) ≪≫
          eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj
            (congrArg StacksBridge.mapObj (Limits.pullback.lift_snd _ _ _))).symm) ≪≫
        (eqToIso (hBobj _)).symm⟩
  let fromPW : ∀ (b : Schemeᵒᵖ) (y : (StacksBridge.isomPointwise a' b').obj b),
      R.space.obj b := fun b y =>
    R.pointOf ⟨StacksBridge.mapObj (y.1 ≫ pr1), StacksBridge.mapObj (y.1 ≫ pr2),
      (eqToIso (hAobj y.1)).symm ≪≫ y.2 ≪≫ eqToIso (hBobj y.1)⟩
  -- A point of `R` from a map to `W'` whose components are the projections of `x`.
  have hpointObjCast : ∀ {b : Schemeᵒᵖ} (x : R.space.obj b) (t : b.unop ⟶ W')
      (ht1 : t ≫ pr1 = R.toSource.app b x) (ht2 : t ≫ pr2 = R.toBase.app b x)
      (i : (a'.app ⟨b⟩).toFunctor.obj (StacksBridge.mapObj t) ≅
        (b'.app ⟨b⟩).toFunctor.obj (StacksBridge.mapObj t))
      (hi : (eqToIso (hAobj t)).symm ≪≫ i ≪≫ eqToIso (hBobj t) =
        eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj (congrArg StacksBridge.mapObj ht1)) ≪≫
          eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj (hobjOfFst x).symm) ≪≫
          (R.objOf x).iso ≪≫
          eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj (hobjOfSnd x)) ≪≫
          eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj (congrArg StacksBridge.mapObj ht2.symm))),
      R.pointOf ⟨StacksBridge.mapObj (t ≫ pr1), StacksBridge.mapObj (t ≫ pr2),
        (eqToIso (hAobj t)).symm ≪≫ i ≪≫ eqToIso (hBobj t)⟩ = x := by
      intro b x t ht1 ht2 i hi
      refine ((R.pointOf_eq_iff).mpr ⟨?_⟩).trans (R.pointOf_objOf x)
      refine CategoricalPullback.mkIso
        (eqToIso ((congrArg StacksBridge.mapObj ht1).trans (hobjOfFst x).symm))
        (eqToIso ((congrArg StacksBridge.mapObj ht2).trans (hobjOfSnd x).symm)) ?_
      have hi' := congrArg Iso.hom hi
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
        CategoryTheory.eqToIso.inv] at hi'
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
        CategoryTheory.eqToIso.inv, eqToHom_map, eqToHom_trans]
      rw [hi']
      simp only [Category.assoc, eqToHom_trans, CategoryTheory.eqToHom_trans_assoc, heqId,
        Category.id_comp, Category.comp_id]
  have hhomInv : ∀ (b : Schemeᵒᵖ) (x : R.space.obj b), fromPW b (toPW b x) = x := by
      intro b x
      have ht1 : (toPW b x).fst ≫ pr1 = R.toSource.app b x :=
        Limits.pullback.lift_fst _ _ _
      have ht2 : (toPW b x).fst ≫ pr2 = R.toBase.app b x :=
        Limits.pullback.lift_snd _ _ _
      refine hpointObjCast x (toPW b x).fst ht1 ht2 (toPW b x).snd ?_
      have hsndEq : (toPW b x).snd =
          eqToIso (hAobj _) ≪≫
            (eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
                (congrArg StacksBridge.mapObj (Limits.pullback.lift_fst _ _ _))) ≪≫
              eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj (hobjOfFst x).symm) ≪≫
              (R.objOf x).iso ≪≫
              eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj (hobjOfSnd x)) ≪≫
              eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj
                (congrArg StacksBridge.mapObj (Limits.pullback.lift_snd _ _ _))).symm) ≪≫
            (eqToIso (hBobj _)).symm := rfl
      rw [hsndEq]
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
        CategoryTheory.eqToIso.inv, Category.assoc, eqToHom_trans,
        CategoryTheory.eqToHom_trans_assoc, heqId, Category.id_comp, Category.comp_id]
  have hinvHom : ∀ (b : Schemeᵒᵖ) (y : (StacksBridge.isomPointwise a' b').obj b),
      toPW b (fromPW b y) = y := by
      intro b y
      obtain ⟨t, i⟩ := y
      have hf1 : R.toSource.app b (fromPW b ⟨t, i⟩) = t ≫ pr1 := (hpointFst _).1
      have hf2 : R.toBase.app b (fromPW b ⟨t, i⟩) = t ≫ pr2 := (hpointFst _).2
      have hfst : (toPW b (fromPW b ⟨t, i⟩)).fst = t := by
        apply Limits.pullback.hom_ext
        · calc (toPW b (fromPW b ⟨t, i⟩)).fst ≫ pr1
              = R.toSource.app b (fromPW b ⟨t, i⟩) := Limits.pullback.lift_fst _ _ _
            _ = t ≫ pr1 := hf1
        · calc (toPW b (fromPW b ⟨t, i⟩)).fst ≫ pr2
              = R.toBase.app b (fromPW b ⟨t, i⟩) := Limits.pullback.lift_snd _ _ _
            _ = t ≫ pr2 := hf2
      have hsndEq : (toPW b (fromPW b ⟨t, i⟩)).snd =
          eqToIso (hAobj _) ≪≫
            (eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
                (congrArg StacksBridge.mapObj (Limits.pullback.lift_fst _ _ _))) ≪≫
              eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
                (hobjOfFst (fromPW b ⟨t, i⟩)).symm) ≪≫
              (R.objOf (fromPW b ⟨t, i⟩)).iso ≪≫
              eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj
                (hobjOfSnd (fromPW b ⟨t, i⟩))) ≪≫
              eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj
                (congrArg StacksBridge.mapObj (Limits.pullback.lift_snd _ _ _))).symm) ≪≫
            (eqToIso (hBobj _)).symm := rfl
      obtain ⟨e⟩ := hobjPoint ⟨StacksBridge.mapObj (t ≫ pr1),
        StacksBridge.mapObj (t ≫ pr2),
        (eqToIso (hAobj t)).symm ≪≫ i ≪≫ eqToIso (hBobj t)⟩
      have hf' : (R.objOf (fromPW b ⟨t, i⟩)).fst =
          StacksBridge.mapObj (t ≫ pr1) :=
        (hobjOfFst _).trans (congrArg StacksBridge.mapObj hf1)
      have hs' : (R.objOf (fromPW b ⟨t, i⟩)).snd =
          StacksBridge.mapObj (t ≫ pr2) :=
        (hobjOfSnd _).trans (congrArg StacksBridge.mapObj hf2)
      have hcast2 := congrArg Iso.hom (hcastIso hf' hs' rfl rfl e)
      refine Sigma.ext hfst ?_
      refine HEq.trans (cast_heq (congrArg (fun q => (a'.app ⟨b⟩).toFunctor.obj
        (StacksBridge.mapObj q) ≅ (b'.app ⟨b⟩).toFunctor.obj
        (StacksBridge.mapObj q)) hfst) _).symm (heq_of_eq ?_)
      have hcastEq := hcastCongr
        (A := fun q => (a'.app ⟨b⟩).toFunctor.obj (StacksBridge.mapObj q))
        (B := fun q => (b'.app ⟨b⟩).toFunctor.obj (StacksBridge.mapObj q))
        hfst ((toPW b (fromPW b ⟨t, i⟩)).snd)
      rw [hcastEq, hsndEq]
      calc (eqToIso (congrArg (fun q => (a'.app ⟨b⟩).toFunctor.obj
              (StacksBridge.mapObj q)) hfst)).symm ≪≫
            (eqToIso (hAobj _) ≪≫
              (eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
                  (congrArg StacksBridge.mapObj (Limits.pullback.lift_fst _ _ _))) ≪≫
                eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
                  (hobjOfFst (fromPW b ⟨t, i⟩)).symm) ≪≫
                (R.objOf (fromPW b ⟨t, i⟩)).iso ≪≫
                eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj
                  (hobjOfSnd (fromPW b ⟨t, i⟩))) ≪≫
                eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj
                  (congrArg StacksBridge.mapObj (Limits.pullback.lift_snd _ _ _))).symm) ≪≫
              (eqToIso (hBobj _)).symm) ≪≫
            eqToIso (congrArg (fun q => (b'.app ⟨b⟩).toFunctor.obj
              (StacksBridge.mapObj q)) hfst)
          = eqToIso (hAobj t) ≪≫
              ((eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj hf')).symm ≪≫
                (R.objOf (fromPW b ⟨t, i⟩)).iso ≪≫
                eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj hs')) ≪≫
              (eqToIso (hBobj t)).symm := by
            apply Iso.ext
            simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
              CategoryTheory.eqToIso.inv, Category.assoc, eqToHom_trans,
              CategoryTheory.eqToHom_trans_assoc]
        _ = eqToIso (hAobj t) ≪≫
              ((eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj rfl)).symm ≪≫
                ((eqToIso (hAobj t)).symm ≪≫ i ≪≫ eqToIso (hBobj t)) ≪≫
                eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj rfl)) ≪≫
              (eqToIso (hBobj t)).symm := by
            rw [hcastIso hf' hs' rfl rfl e]
        _ = i := by
            apply Iso.ext
            simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
              CategoryTheory.eqToIso.inv, Category.assoc, eqToHom_trans,
              CategoryTheory.eqToHom_trans_assoc, heqId, Category.id_comp,
              Category.comp_id, CategoryTheory.eqToIso_refl, Iso.refl_inv, Iso.refl_hom]
  -- `appCompIso` for the composites `a'`, `b'` in terms of `appCompIso` for
  -- `f`, `rV`: precomposing with `schemeStackMap pr1` resp. `pr2`.
  have hvcompHom : ∀ {F G H : SchPseudofunctor.{u}} (η : F ⟶ G) (θ : G ⟶ H)
      {W W' : Schemeᵒᵖ} (uu : W ⟶ W') (x : F.obj ⟨W⟩),
      ((η.vcomp θ).naturality uu.toLoc).hom.toNatTrans.app x =
        (θ.app ⟨W'⟩).toFunctor.map ((η.naturality uu.toLoc).hom.toNatTrans.app x) ≫
          (θ.naturality uu.toLoc).hom.toNatTrans.app ((η.app ⟨W⟩).toFunctor.obj x) := by
    intro F G H η θ W W' uu x
    change (𝟙 _ ≫ (θ.app ⟨W'⟩).toFunctor.map ((η.naturality uu.toLoc).hom.toNatTrans.app x) ≫
        𝟙 _ ≫ (θ.naturality uu.toLoc).hom.toNatTrans.app ((η.app ⟨W⟩).toFunctor.obj x) ≫ 𝟙 _) = _
    simp only [Category.id_comp, Category.comp_id]
  have happA : ∀ {X Y : Schemeᵒᵖ} (w : X ⟶ Y) (t : X.unop ⟶ W'),
      StacksBridge.appCompIso a' w.unop t =
        eqToIso (hAobj (w.unop ≫ t)) ≪≫
          eqToIso (congrArg (f.app ⟨Y⟩).toFunctor.obj
            (congrArg StacksBridge.mapObj (Category.assoc w.unop t pr1))) ≪≫
          StacksBridge.appCompIso f w.unop (t ≫ pr1) ≪≫
          ((Z.X.toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.mapIso
            (eqToIso (hAobj t))).symm := by
    intro X Y w t
    apply Iso.ext
    rw [StacksBridge.appCompIso_hom]
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
      CategoryTheory.eqToIso.inv, CategoryTheory.Functor.mapIso_inv,
      CategoryTheory.Functor.mapIso_hom, Category.assoc, eqToHom_map]
    rw [StacksBridge.appCompIso_hom f w.unop (t ≫ pr1)]
    simp only [Category.assoc]
    have hβobj : ∀ {b : Scheme.{u}} (s : b ⟶ W'),
        ((HodgeAtoms.schemeStackMap pr1).app (.mk (op b))).toFunctor.obj
          (StacksBridge.mapObj s) = StacksBridge.mapObj (s ≫ pr1) := by
      intro b s
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op b)).injective
      simp only [HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
      rfl
    have hβeq : (((schemeStack W').toSchPseudofunctor.map w.unop.op.toLoc ≫
          (HodgeAtoms.schemeStackMap pr1).app ⟨Y⟩).toFunctor.obj (StacksBridge.mapObj t)) =
        (((HodgeAtoms.schemeStackMap pr1).app ⟨X⟩ ≫
          (schemeStack U).toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.obj
          (StacksBridge.mapObj t)) := by
      simp only [CategoryTheory.Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
        StacksBridge.schemeStack_map_toLoc_mapObj, hβobj, Opposite.unop_op]
      exact congrArg StacksBridge.mapObj (Category.assoc w.unop t pr1)
    have hβ : ((HodgeAtoms.schemeStackMap pr1).naturality w.unop.op.toLoc).hom.toNatTrans.app
        (StacksBridge.mapObj t) = eqToHom hβeq :=
      Discrete.hom_eq
    have hav : (a'.naturality w.unop.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj t) =
        (f.app ⟨Y⟩).toFunctor.map
            (((HodgeAtoms.schemeStackMap pr1).naturality w.unop.op.toLoc).hom.toNatTrans.app
              (StacksBridge.mapObj t)) ≫
          (f.naturality w.unop.op.toLoc).hom.toNatTrans.app
            (((HodgeAtoms.schemeStackMap pr1).app ⟨X⟩).toFunctor.obj (StacksBridge.mapObj t)) :=
      hvcompHom (HodgeAtoms.schemeStackMap pr1) f w.unop.op (StacksBridge.mapObj t)
    have hgoal : (f.app ⟨Y⟩).toFunctor.map
            (((HodgeAtoms.schemeStackMap pr1).naturality w.unop.op.toLoc).hom.toNatTrans.app
              (StacksBridge.mapObj t)) ≫
          (f.naturality w.unop.op.toLoc).hom.toNatTrans.app
            (((HodgeAtoms.schemeStackMap pr1).app ⟨X⟩).toFunctor.obj (StacksBridge.mapObj t)) =
        eqToHom (congrArg (f.app ⟨Y⟩).toFunctor.obj hβeq) ≫
          eqToHom (congrArg (f.app ⟨Y⟩).toFunctor.obj
            (congrArg ((schemeStack U).toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.obj
              (hβobj t))) ≫
          (f.naturality w.unop.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj (t ≫ pr1)) ≫
          eqToHom (congrArg (fun q => ((Z.X.toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.obj
            ((f.app ⟨X⟩).toFunctor.obj q))) (hβobj t).symm) := by
      have hnat := (f.naturality w.unop.op.toLoc).hom.toNatTrans.naturality (eqToHom (hβobj t))
      simp only [CategoryTheory.Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
        CategoryTheory.Functor.comp_map, eqToHom_map] at hnat
      have h2 : eqToHom (congrArg (f.app ⟨Y⟩).toFunctor.obj
              (congrArg ((schemeStack U).toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.obj
                (hβobj t))) ≫
            (f.naturality w.unop.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj (t ≫ pr1)) ≫
            eqToHom (congrArg (fun q => ((Z.X.toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.obj
              ((f.app ⟨X⟩).toFunctor.obj q))) (hβobj t).symm) =
          (f.naturality w.unop.op.toLoc).hom.toNatTrans.app
            (((HodgeAtoms.schemeStackMap pr1).app ⟨X⟩).toFunctor.obj (StacksBridge.mapObj t)) := by
        rw [← Category.assoc
          (eqToHom (congrArg (f.app ⟨Y⟩).toFunctor.obj
            (congrArg ((schemeStack U).toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.obj
              (hβobj t))))
          ((f.naturality w.unop.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj (t ≫ pr1)))
          (eqToHom (congrArg (fun q => ((Z.X.toSchPseudofunctor.map
            w.unop.op.toLoc).toFunctor.obj ((f.app ⟨X⟩).toFunctor.obj q))) (hβobj t).symm)),
          hnat]
        simp only [Category.assoc, eqToHom_trans, CategoryTheory.eqToHom_trans_assoc, heqId,
          Category.comp_id]
      rw [hβ, eqToHom_map, ← h2]
    rw [hav, hgoal]
    simp only [CategoryTheory.Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
      eqToHom_map, Category.assoc, eqToHom_trans,
      CategoryTheory.eqToHom_trans_assoc, heqId, Category.id_comp, Category.comp_id, hAobj,
      StacksBridge.schemeStack_map_toLoc_mapObj, Opposite.unop_op]
    conv_lhs => erw [CategoryTheory.eqToHom_trans_assoc]
    rfl
  have happB : ∀ {X Y : Schemeᵒᵖ} (w : X ⟶ Y) (t : X.unop ⟶ W'),
      StacksBridge.appCompIso b' w.unop t =
        eqToIso (hBobj (w.unop ≫ t)) ≪≫
          eqToIso (congrArg (rV.app ⟨Y⟩).toFunctor.obj
            (congrArg StacksBridge.mapObj (Category.assoc w.unop t pr2))) ≪≫
          StacksBridge.appCompIso rV w.unop (t ≫ pr2) ≪≫
          ((Z.X.toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.mapIso
            (eqToIso (hBobj t))).symm := by
    intro X Y w t
    apply Iso.ext
    rw [StacksBridge.appCompIso_hom]
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.eqToIso.hom,
      CategoryTheory.eqToIso.inv, CategoryTheory.Functor.mapIso_inv,
      CategoryTheory.Functor.mapIso_hom, Category.assoc, eqToHom_map]
    rw [StacksBridge.appCompIso_hom rV w.unop (t ≫ pr2)]
    simp only [Category.assoc]
    have hβobj : ∀ {b : Scheme.{u}} (s : b ⟶ W'),
        ((HodgeAtoms.schemeStackMap pr2).app (.mk (op b))).toFunctor.obj
          (StacksBridge.mapObj s) = StacksBridge.mapObj (s ≫ pr2) := by
      intro b s
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F))) (op b)).injective
      simp only [HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
      rfl
    have hβeq : (((schemeStack W').toSchPseudofunctor.map w.unop.op.toLoc ≫
          (HodgeAtoms.schemeStackMap pr2).app ⟨Y⟩).toFunctor.obj (StacksBridge.mapObj t)) =
        (((HodgeAtoms.schemeStackMap pr2).app ⟨X⟩ ≫
          (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.obj
          (StacksBridge.mapObj t)) := by
      simp only [CategoryTheory.Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
        StacksBridge.schemeStack_map_toLoc_mapObj, hβobj, Opposite.unop_op]
      exact congrArg StacksBridge.mapObj (Category.assoc w.unop t pr2)
    have hβ : ((HodgeAtoms.schemeStackMap pr2).naturality w.unop.op.toLoc).hom.toNatTrans.app
        (StacksBridge.mapObj t) = eqToHom hβeq :=
      Discrete.hom_eq
    have hav : (b'.naturality w.unop.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj t) =
        (rV.app ⟨Y⟩).toFunctor.map
            (((HodgeAtoms.schemeStackMap pr2).naturality w.unop.op.toLoc).hom.toNatTrans.app
              (StacksBridge.mapObj t)) ≫
          (rV.naturality w.unop.op.toLoc).hom.toNatTrans.app
            (((HodgeAtoms.schemeStackMap pr2).app ⟨X⟩).toFunctor.obj (StacksBridge.mapObj t)) :=
      hvcompHom (HodgeAtoms.schemeStackMap pr2) rV w.unop.op (StacksBridge.mapObj t)
    have hgoal : (rV.app ⟨Y⟩).toFunctor.map
            (((HodgeAtoms.schemeStackMap pr2).naturality w.unop.op.toLoc).hom.toNatTrans.app
              (StacksBridge.mapObj t)) ≫
          (rV.naturality w.unop.op.toLoc).hom.toNatTrans.app
            (((HodgeAtoms.schemeStackMap pr2).app ⟨X⟩).toFunctor.obj (StacksBridge.mapObj t)) =
        eqToHom (congrArg (rV.app ⟨Y⟩).toFunctor.obj hβeq) ≫
          eqToHom (congrArg (rV.app ⟨Y⟩).toFunctor.obj
            (congrArg ((schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.obj
              (hβobj t))) ≫
          (rV.naturality w.unop.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj (t ≫ pr2)) ≫
          eqToHom (congrArg (fun q => ((Z.X.toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.obj
            ((rV.app ⟨X⟩).toFunctor.obj q))) (hβobj t).symm) := by
      have hnat := (rV.naturality w.unop.op.toLoc).hom.toNatTrans.naturality (eqToHom (hβobj t))
      simp only [CategoryTheory.Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
        CategoryTheory.Functor.comp_map, eqToHom_map] at hnat
      have h2 : eqToHom (congrArg (rV.app ⟨Y⟩).toFunctor.obj
              (congrArg ((schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.obj
                (hβobj t))) ≫
            (rV.naturality w.unop.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj (t ≫ pr2)) ≫
            eqToHom (congrArg (fun q => ((Z.X.toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.obj
              ((rV.app ⟨X⟩).toFunctor.obj q))) (hβobj t).symm) =
          (rV.naturality w.unop.op.toLoc).hom.toNatTrans.app
            (((HodgeAtoms.schemeStackMap pr2).app ⟨X⟩).toFunctor.obj (StacksBridge.mapObj t)) := by
        rw [← Category.assoc
          (eqToHom (congrArg (rV.app ⟨Y⟩).toFunctor.obj
            (congrArg ((schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.map w.unop.op.toLoc).toFunctor.obj
              (hβobj t))))
          ((rV.naturality w.unop.op.toLoc).hom.toNatTrans.app (StacksBridge.mapObj (t ≫ pr2)))
          (eqToHom (congrArg (fun q => ((Z.X.toSchPseudofunctor.map
            w.unop.op.toLoc).toFunctor.obj ((rV.app ⟨X⟩).toFunctor.obj q))) (hβobj t).symm)),
          hnat]
        simp only [Category.assoc, eqToHom_trans, CategoryTheory.eqToHom_trans_assoc, heqId,
          Category.comp_id]
      rw [hβ, eqToHom_map, ← h2]
    rw [hav, hgoal]
    simp only [CategoryTheory.Cat.Hom.comp_toFunctor, CategoryTheory.Functor.comp_obj,
      eqToHom_map, Category.assoc, eqToHom_trans,
      CategoryTheory.eqToHom_trans_assoc, heqId, Category.id_comp, Category.comp_id, hBobj,
      StacksBridge.schemeStack_map_toLoc_mapObj, Opposite.unop_op]
    conv_lhs => erw [CategoryTheory.eqToHom_trans_assoc]
    rfl
  have hInvNat : ∀ {X Y : Schemeᵒᵖ} (w : X ⟶ Y) (y : (StacksBridge.isomPointwise a' b').obj X),
      fromPW Y ((StacksBridge.isomPointwise a' b').map w y) =
        R.space.map w (fromPW X y) := by
    intro X Y w ⟨t, i⟩
    rw [StacksBridge.isomPointwise_map_apply]
    show R.pointOf ⟨StacksBridge.mapObj ((w.unop ≫ t) ≫ pr1),
        StacksBridge.mapObj ((w.unop ≫ t) ≫ pr2),
        (eqToIso (hAobj (w.unop ≫ t))).symm ≪≫
          StacksBridge.transpIso w.unop i ≪≫ eqToIso (hBobj (w.unop ≫ t))⟩ =
      R.space.map w (R.pointOf ⟨StacksBridge.mapObj (t ≫ pr1),
        StacksBridge.mapObj (t ≫ pr2),
        (eqToIso (hAobj t)).symm ≪≫ i ≪≫ eqToIso (hBobj t)⟩)
    rw [← R.pointOf_restrict w ⟨StacksBridge.mapObj (t ≫ pr1),
      StacksBridge.mapObj (t ≫ pr2),
      (eqToIso (hAobj t)).symm ≪≫ i ≪≫ eqToIso (hBobj t)⟩]
    refine (R.pointOf_eq_iff).mpr ⟨?_⟩
    apply CategoricalPullback.mkIso
    case eₗ =>
      apply eqToIso
      rw [TauCeti.Stack.twoFiberProduct.map_obj_fst,
        StacksBridge.schemeStack_map_toLoc_mapObj]
      exact congrArg StacksBridge.mapObj (Category.assoc w.unop t pr1)
    case eᵣ =>
      apply eqToIso
      rw [TauCeti.Stack.twoFiberProduct.map_obj_snd,
        StacksBridge.schemeStack_map_toLoc_mapObj]
      exact congrArg StacksBridge.mapObj (Category.assoc w.unop t pr2)
    case w =>
      have happAh := congrArg Iso.hom (happA w t)
      have happBh := congrArg Iso.inv (happB w t)
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
        CategoryTheory.eqToIso.hom, CategoryTheory.eqToIso.inv,
        CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.mapIso_inv,
        eqToHom_map, Category.assoc, eqToHom_trans,
        CategoryTheory.eqToHom_trans_assoc] at happAh happBh ⊢
      rw [StacksBridge.transpIso_hom, happAh, happBh]
      simp only [TauCeti.Stack.twoFiberProduct.map_obj_iso,
        TauCeti.Stack.twoFiberProduct.mapIso_hom, TauCeti.Stack.twoFiberProduct.map_obj_fst,
        TauCeti.Stack.twoFiberProduct.map_obj_snd, StacksBridge.appCompIso_hom,
        StacksBridge.appCompIso_inv, CategoryTheory.Cat.Hom.comp_toFunctor,
        CategoryTheory.Functor.comp_obj, StacksBridge.schemeStack_map_toLoc_mapObj,
        CategoryTheory.Functor.map_comp, eqToHom_map, Iso.trans_hom, Iso.symm_hom,
        CategoryTheory.eqToIso.hom, CategoryTheory.eqToIso.inv, Category.assoc,
        eqToHom_trans, CategoryTheory.eqToHom_trans_assoc, heqId, hAobj, hBobj,
        Category.id_comp, Category.comp_id, Opposite.op_unop]
      conv_rhs =>
        pattern (occs := 4) eqToHom _
        erw [eqToHom_refl]
      try erw [Category.comp_id]
      try rfl
  let homT : R.space ⟶ StacksBridge.isomPointwise a' b' :=
    { app := fun b => TypeCat.ofHom (toPW b)
      naturality := by
        intro X Y w
        refine ConcreteCategory.ext_apply fun x => ?_
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
        have hinj : Function.Injective (fromPW Y) := fun y1 y2 h => by
          have h2 := congrArg (toPW Y) h
          rwa [hinvHom, hinvHom] at h2
        apply hinj
        show fromPW Y (toPW Y (R.space.map w x)) =
          fromPW Y ((StacksBridge.isomPointwise a' b').map w (toPW X x))
        rw [hhomInv, hInvNat, hhomInv] }
  let invT : StacksBridge.isomPointwise a' b' ⟶ R.space :=
    { app := fun b => TypeCat.ofHom (fromPW b)
      naturality := by
        intro b b' w
        refine ConcreteCategory.ext_apply fun y => ?_
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
        exact hInvNat w y }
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
