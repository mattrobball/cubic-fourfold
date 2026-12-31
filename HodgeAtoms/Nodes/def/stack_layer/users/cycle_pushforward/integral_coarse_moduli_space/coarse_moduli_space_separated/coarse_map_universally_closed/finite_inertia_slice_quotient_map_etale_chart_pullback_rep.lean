module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.twoFibreProduct_map_obj_iso_hom
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_chart_pullback_rep_beta
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_chart_pullback_rep_pullback_iso

/-!
# Pullback of the transported class map, identified with a representation of the atlas
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Pullback identification for the transported class map, for an arbitrary target presheaf
`Q` with a point classification of the fibres of `W0 ×_X h_T`: every point of `Q` is the
class of some object, classes agree exactly on isomorphic objects, and classes are natural
under restriction. This uses only the atlas `a0` with its flat/locally finitely presented
and surjective representability, the map `f0`, and thinness of the fibres of
`W0 ×_X h_T`; no algebraicity of `Q` and no gluing data for `a0` are assumed. For the
chart `Q` is the presheaf of isomorphism classes (classification by `isoClass`), and the
same lemma applies with `Q` the space of a representation of `W0 ×_X h_T` (classification
by its `pointOf`). For a scheme point `g : h_T' ⟶ Q` with representative object `c`, the
pullback of the transported class map `B.space ⟶ Q` along `g` is isomorphic, over `h_T'`,
to the space of the representation of `h_U' ×_{W0} h_T'` attached to the point `c.fst`
given by representability of the atlas `a0`, and that representation's projection to
`h_T'` is flat and locally of finite presentation on some etale presentation and
surjective on some etale presentation. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_chart_pullback_rep"]
theorem finiteInertia_sliceQuotientMapEtaleChartPullbackRep (X W0 : StackInGroupoids.{u})
    (U' : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (ha0 : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (f0 : StackInGroupoids.Hom W0 X) :
    ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
      (B : SpaceRep (a0.vcomp f0) t)
      (hthin : ∀ b : Scheme.{u}ᵒᵖ, Quiver.IsThin
        (CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))
      (Q : SchemePresheaf.{u})
      (cls : ∀ b : Scheme.{u}ᵒᵖ,
        CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor → Q.obj b)
      (hcls_surj : ∀ (b : Scheme.{u}ᵒᵖ) (y : Q.obj b), ∃ c, cls b c = y)
      (hcls_eq : ∀ (b : Scheme.{u}ᵒᵖ)
        (c d : CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
        cls b c = cls b d ↔ Nonempty (c ≅ d))
      (hcls_nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b')
        (c : CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
        Q.map v (cls b c) =
          cls b' ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v).obj c)),
      ∃ (cm : B.space ⟶ Q),
        (∀ (b : Scheme.{u}ᵒᵖ) (x : B.space.obj b),
          cm.app b x = cls b ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst,
            (B.objOf x).snd, (B.objOf x).iso⟩) ∧
        ∀ (T' : Scheme.{u}) (g : yoneda.obj T' ⟶ Q),
          ∃ (c : CategoricalPullback (f0.app ⟨op T'⟩).toFunctor (t.app ⟨op T'⟩).toFunctor)
            (Srep : SpaceRep a0 (pointTrans W0.toSchPseudofunctor T' c.fst))
            (e : Srep.space ≅ pullback cm g),
            cls (op T') c = yonedaEquiv g ∧
            e.hom ≫ pullback.snd cm g = Srep.toBase ∧
            HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) Srep.toBase ∧
            HoldsViaSome @Surjective Srep.toBase := by
  intro T t B hthin Q cls hcls_surj hcls_eq hcls_nat
  -- The transported class map `cm`.
  obtain ⟨cm, hcm⟩ : ∃ cm : B.space ⟶ Q, ∀ (b : Scheme.{u}ᵒᵖ) (x : B.space.obj b),
      cm.app b x = cls b ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst,
        (B.objOf x).snd, (B.objOf x).iso⟩ := by
    refine ⟨{ app := fun b => TypeCat.ofHom fun x => (cls b
              ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst, (B.objOf x).snd,
                (B.objOf x).iso⟩)
              naturality := ?_ }, fun b x => rfl⟩
    intro b b' v
    ext x
    show cls b' ⟨(a0.app ⟨b'⟩).toFunctor.obj (B.objOf (B.space.map v x)).fst,
        (B.objOf (B.space.map v x)).snd, (B.objOf (B.space.map v x)).iso⟩ =
      Q.map v (cls b ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst,
        (B.objOf x).snd, (B.objOf x).iso⟩)
    rw [hcls_nat v ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst,
      (B.objOf x).snd, (B.objOf x).iso⟩]
    apply (hcls_eq b' _ _).mpr
    have hγ : B.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) t v).obj
        (B.objOf x)) = B.space.map v x := by
      rw [SpaceRep.pointOf_restrict, SpaceRep.pointOf_objOf]
    obtain ⟨γ⟩ := B.pointOf_eq_iff.mp (hγ.trans (B.pointOf_objOf _).symm)
    -- Transport along `a0` on fibres over `b'`.
    let TF : CategoricalPullback ((a0.vcomp f0).app ⟨b'⟩).toFunctor
        (t.app ⟨b'⟩).toFunctor ⥤
        CategoricalPullback (f0.app ⟨b'⟩).toFunctor (t.app ⟨b'⟩).toFunctor :=
      { obj := fun o => ⟨(a0.app ⟨b'⟩).toFunctor.obj o.fst, o.snd, o.iso⟩
        map := fun φ => ⟨(a0.app ⟨b'⟩).toFunctor.map φ.fst, φ.snd, φ.w⟩
        map_id := fun o => by ext <;> simp
        map_comp := fun φ ψ => by ext <;> simp }
    have hvcomp : ∀ y : (schemeStack U').toSchPseudofunctor.obj ⟨b⟩,
        ((a0.vcomp f0).naturality v.toLoc).hom.toNatTrans.app y =
        (f0.app ⟨b'⟩).toFunctor.map
          ((a0.naturality v.toLoc).hom.toNatTrans.app y) ≫
          (f0.naturality v.toLoc).hom.toNatTrans.app
            ((a0.app ⟨b⟩).toFunctor.obj y) := by
      intro y
      let m := (f0.app ⟨b'⟩).toFunctor.map ((a0.naturality v.toLoc).hom.toNatTrans.app y)
      let n := (f0.naturality v.toLoc).hom.toNatTrans.app ((a0.app ⟨b⟩).toFunctor.obj y)
      first
      | change (𝟙 _ ≫ m ≫ 𝟙 _ ≫ n ≫ 𝟙 _) = m ≫ n
      | change (𝟙 _ ≫ m ≫ n ≫ 𝟙 _) = m ≫ n
      | change (((𝟙 _ ≫ m) ≫ 𝟙 _) ≫ n) ≫ 𝟙 _ = m ≫ n
      simp only [Category.id_comp, Category.comp_id]
    have commIso : TF.obj ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (a0.vcomp f0) t v).obj
        (B.objOf x)) ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v).obj
          ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst, (B.objOf x).snd,
            (B.objOf x).iso⟩ :=
      CategoricalPullback.mkIso
        ((Cat.Hom.toNatIso (a0.naturality v.toLoc)).app (B.objOf x).fst)
        (Iso.refl _) (by
          show (f0.app ⟨b'⟩).toFunctor.map
              ((Cat.Hom.toNatIso (a0.naturality v.toLoc)).app (B.objOf x).fst).hom ≫
            (TauCeti.Stack.twoFiberProduct.mapIso f0 t v
              ⟨(a0.app ⟨b⟩).toFunctor.obj (B.objOf x).fst, (B.objOf x).snd,
                (B.objOf x).iso⟩).hom =
            (TauCeti.Stack.twoFiberProduct.mapIso (a0.vcomp f0) t v (B.objOf x)).hom ≫
              (t.app ⟨b'⟩).toFunctor.map (𝟙 _)
          simp only [TauCeti.Stack.twoFiberProduct.mapIso_hom]
          rw [hvcomp]
          erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.assoc]
          all_goals rfl)
    exact ⟨(TF.mapIso γ).symm ≪≫ commIso⟩
  refine ⟨cm, hcm, ?_⟩
  · intro T' g
    obtain ⟨c, hc⟩ := hcls_surj (op T') (yonedaEquiv g)
    obtain ⟨Srep, hSflat⟩ := ha0.2.2 T' (pointTrans W0.toSchPseudofunctor T' c.fst)
    obtain ⟨Srep2, hSsurj2⟩ := ha0surj.2.2 T' (pointTrans W0.toSchPseudofunctor T' c.fst)
    obtain ⟨φiso, hφ⟩ := spaceRep_space_iso Srep Srep2
    have hSsurj : HoldsViaSome @Surjective Srep.toBase := by
      obtain ⟨π, hπ⟩ := hSsurj2
      let π' : EtalePresentation Srep.space :=
        ⟨π.U, π.a ≫ φiso.symm.hom, π.isEtaleAtlas.comp_iso φiso.symm⟩
      refine ⟨π', ?_⟩
      have hπ' : π'.a ≫ Srep.toBase = π.a ≫ Srep2.toBase := by
        simp only [π', Category.assoc]
        rw [← hφ]
        simp [Category.assoc]
      rw [hπ']
      exact hπ
    -- Objects of a scheme fibre are determined by their underlying morphism, and
    -- morphisms there are equality morphisms.
    have hdisc_eq : ∀ {U : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
        {x y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩},
        Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b x =
          Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b y → x = y :=
      fun h => (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj _) _).injective h
    have hdisc_hom : ∀ {U : Scheme.{u}} {b : Scheme.{u}ᵒᵖ}
        {x y : (schemeStack U).toSchPseudofunctor.obj ⟨b⟩} (φ : x ⟶ y),
        φ = eqToHom (hdisc_eq (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U) φ)) :=
      fun _ => Discrete.hom_eq
    -- The point-trans object at a scheme point is the restriction of `c.fst`.
    have hpt_gen : ∀ {b : Scheme.{u}ᵒᵖ}
        (s : (schemeStack T').toSchPseudofunctor.obj ⟨b⟩),
        ((pointTrans W0.toSchPseudofunctor T' c.fst).app ⟨b⟩).toFunctor.obj s =
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T') b s).op).obj c).fst) := by
      intro b s
      rw [TauCeti.Stack.twoFiberProduct.map_obj_fst]
      exact CategoryTheory.Pseudofunctor.yonedaPullbackApp_toFunctor_obj
        W0.toSchPseudofunctor T' c.fst ⟨b⟩ s
    -- The class of a restricted `c` is the value of `g`.
    have hgτ : ∀ {b : Scheme.{u}ᵒᵖ} (τ : b.unop ⟶ T'),
        g.app b τ = cls b ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t τ.op).obj c) := by
      intro b τ
      have h1 : g.app b τ = Q.map τ.op (g.app (op T') (𝟙 T')) := by
        simpa using g.naturality_apply τ.op (𝟙 T')
      rw [h1]
      show Q.map τ.op (yonedaEquiv g) = _
      rw [← hc, hcls_nat]
    -- Transport along `a0` on fibres.
    let TF : ∀ b : Scheme.{u}ᵒᵖ, CategoricalPullback ((a0.vcomp f0).app ⟨b⟩).toFunctor
        (t.app ⟨b⟩).toFunctor ⥤
        CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      fun b => { obj := fun o => ⟨(a0.app ⟨b⟩).toFunctor.obj o.fst, o.snd, o.iso⟩
                 map := fun φ => ⟨(a0.app ⟨b⟩).toFunctor.map φ.fst, φ.snd, φ.w⟩
                 map_id := fun o => by ext <;> simp
                 map_comp := fun φ ψ => by ext <;> simp }
    -- The composite object in the `B` fibre attached to a point of `Srep`.
    let dOf : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
        CategoricalPullback ((a0.vcomp f0).app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor :=
      fun {b} y => ⟨(Srep.objOf y).fst,
        ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
          (Srep.toBase.app b y).op).obj c).snd,
        ((f0.app ⟨b⟩).toFunctor.mapIso (Srep.objOf y).iso) ≪≫
          eqToIso (congrArg (f0.app ⟨b⟩).toFunctor.obj (hpt_gen (Srep.objOf y).snd)) ≪≫
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
            (Srep.toBase.app b y).op).obj c).iso)⟩
    have hdOf_fst : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
        (dOf y).fst = (Srep.objOf y).fst := fun y => rfl
    have hdOf_snd : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
        (dOf y).snd = (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
          (Srep.toBase.app b y).op).obj c).snd) := fun y => rfl
    have hdOf_iso_hom : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
        (dOf y).iso.hom =
          (f0.app ⟨b⟩).toFunctor.map (Srep.objOf y).iso.hom ≫
            eqToHom (congrArg (f0.app ⟨b⟩).toFunctor.obj (hpt_gen (Srep.objOf y).snd)) ≫
            (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
              (Srep.toBase.app b y).op).obj c).iso).hom := fun y => rfl
    -- The transported composite object is isomorphic to the restricted `c`.
    have hκ : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
        Nonempty ((TF b).obj (dOf y) ≅
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
            (Srep.toBase.app b y).op).obj c) := by
      intro b y
      refine ⟨CategoricalPullback.mkIso
        ((Srep.objOf y).iso ≪≫ eqToIso (hpt_gen (Srep.objOf y).snd))
        (Iso.refl _) ?_⟩
      show (f0.app ⟨b⟩).toFunctor.map
          (((Srep.objOf y).iso ≪≫ eqToIso (hpt_gen (Srep.objOf y).snd)).hom) ≫
          (((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t
            (Srep.toBase.app b y).op).obj c).iso).hom =
        (dOf y).iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 _)
      rw [hdOf_iso_hom]
      simp only [Iso.trans_hom, CategoryTheory.Functor.map_comp, eqToIso.hom, eqToHom_map,
        CategoryTheory.Functor.map_id]
      exact (Category.assoc _ _ _).trans (Category.comp_id _).symm
    -- The map from `Srep` to `B`.
    obtain ⟨β, hβapp⟩ := finiteInertia_sliceQuotientMapEtaleChartPullbackRepBeta
      X W0 U' a0 f0 T t B T' c Srep
    have hβ_app : ∀ {b : Scheme.{u}ᵒᵖ} (y : Srep.space.obj b),
        β.app b y = B.pointOf (dOf y) := fun y => hβapp y
    have hβcm : β ≫ cm = Srep.toBase ≫ g := by
      ext b y
      show cm.app b (β.app b y) = g.app b (Srep.toBase.app b y)
      rw [hβ_app, hcm, hgτ]
      apply (hcls_eq b _ _).mpr
      obtain ⟨ec⟩ : Nonempty (B.objOf (B.pointOf (dOf y)) ≅ dOf y) :=
        B.pointOf_eq_iff.mp (B.pointOf_objOf _)
      obtain ⟨κ⟩ := hκ y
      exact ⟨(TF b).mapIso ec ≪≫ κ⟩
    let fwd : Srep.space ⟶ pullback cm g := pullback.lift β Srep.toBase hβcm
    have hfwd_fst : fwd ≫ pullback.fst cm g = β := pullback.lift_fst β Srep.toBase hβcm
    have hfwd_snd : fwd ≫ pullback.snd cm g = Srep.toBase :=
      pullback.lift_snd β Srep.toBase hβcm
    have hfwd_iso : IsIso fwd :=
      finiteInertia_sliceQuotientMapEtaleChartPullbackRepPullbackIso
        X W0 U' a0 f0 T t B T' c Srep hthin Q cls hcls_eq hcls_nat cm hcm β hβ_app g hc hβcm
    refine ⟨c, Srep, asIso fwd, hc, ?_, hSflat, hSsurj⟩
    rw [asIso_hom, hfwd_snd]

end HodgeAtoms.Stack
