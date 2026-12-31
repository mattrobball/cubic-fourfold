module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stacks_04S6_bridge
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_bijection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.fibre_comparison_public.compFibreToBaseRestrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.iso_class_presheaf_two_fibre_product_isSheaf_of_thin
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement.etale_atlas_base_change
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The presheaf of isomorphism classes of the fibres of a 2-fibre product of a morphism of
Deligne--Mumford stacks with a scheme point is an algebraic space when the fibres are thin
(at most one morphism between any two objects): take an étale atlas of the source, pull the
point back to the representing algebraic space of the atlas, take a strict étale atlas scheme
of that space, form the scheme kernel pair from the atlas self-overlap and the compatibility
in the target, and take its quotient by the étale equivalence relation; thinness identifies
the quotient with the isomorphism-class presheaf. -/
@[blueprint "def.stack_layer.users.dm_stacks.iso_class_presheaf_algebraic_of_thin"]
theorem isoClassPresheaf_isAlgebraicSpace_of_thin {F G : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom F G) (hF : IsDeligneMumford F) (hG : IsDeligneMumford G)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) G)
    [∀ b : Scheme.{u}ᵒᵖ, Small.{u} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))]
    (hthin : ∀ b : Scheme.{u}ᵒᵖ, ∀ (c d :
      CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Subsingleton (c ⟶ d)) :
    IsAlgebraicSpace (isoClassPresheaf
      (fun b : Scheme.{u}ᵒᵖ =>
        CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
      (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v)
      (fun b => twoFibreProductMapId.{u, u + 1} f t b)
      (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl)) := by
  classical
  let _ : ∀ (α : Type u) [Category.{u} α], Category.{u} (ULift.{u + 1} α) := fun _ _ =>
    CategoryTheory.uliftCategory _
  let D : Scheme.{u}ᵒᵖ → Type (u + 1) := fun b =>
    CategoricalPullback (f.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor
  let M : ∀ {b b' : Scheme.{u}ᵒᵖ}, (b ⟶ b') → (D b ⥤ D b') :=
    fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t v
  let mId : ∀ b, M (𝟙 b) ≅ 𝟭 (D b) := fun b => twoFibreProductMapId.{u, u + 1} f t b
  let mComp : ∀ {b₀ b₁ b₂ : Scheme.{u}ᵒᵖ} (v : b₀ ⟶ b₁) (w : b₁ ⟶ b₂),
      M (v ≫ w) ≅ M v ⋙ M w :=
    fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f t v w (v ≫ w) rfl
  let P : SchemePresheaf.{u} := isoClassPresheaf D M mId mComp
  have hP_sheaf : Presieve.IsSheaf Scheme.fppfTopology P :=
    iso_class_presheaf_two_fibre_product_isSheaf_of_thin f t hthin
  obtain ⟨U, p, hpEt, hpSurj⟩ := hF.exists_etale_atlas
  obtain ⟨R₀, -⟩ := (isRepresentableWith_iff (p.vcomp f)).1
    (hG.isAlgebraicStack.diagonal U (p.vcomp f)) |>.2.2 T t
  obtain ⟨V, aV, haV⟩ := R₀.isAlgebraicSpace.exists_etaleAtlas
  let φ : R₀.space ⟶ P :=
    { app := fun b => TypeCat.ofHom fun y =>
        isoClass M mId mComp ((compFibreToBase p f t b).obj (R₀.objOf y))
      naturality := fun {b b'} v => by
        apply ConcreteCategory.hom_ext
        intro y
        change isoClass M mId mComp
            ((compFibreToBase p f t b').obj (R₀.objOf (R₀.space.map v y))) =
          P.map v (isoClass M mId mComp ((compFibreToBase p f t b).obj (R₀.objOf y)))
        rw [map_isoClass]
        refine (isoClass_eq_iff M mId mComp).2 ?_
        let e₁ : R₀.objOf (R₀.space.map v y) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (p.vcomp f) t v).obj (R₀.objOf y) :=
          (R₀.naturality v).app (show ULift.{u + 1} (Discrete (R₀.space.obj b)) from ⟨⟨y⟩⟩)
        let e₂ := compFibreToBaseRestrict.{u, u + 1, u, u + 1} p f t v (R₀.objOf y)
        exact ⟨(compFibreToBase p f t b').mapIso e₁ ≪≫ e₂⟩ }
  let q : yoneda.obj V ⟶ P := aV ≫ φ
  have hRep : ∀ (W : Scheme.{u}) (g : yoneda.obj W ⟶ P),
      ∃ (A : Scheme.{u}ᵒᵖ ⥤ Type u) (p₁ : A ⟶ yoneda.obj V) (p₂ : A ⟶ yoneda.obj W),
        IsPullback p₁ p₂ q g ∧
        Presieve.IsSheaf Scheme.fppfTopology A ∧
        (∃ (E : Scheme.{u}) (aE : yoneda.obj E ⟶ A),
          MorphismProperty.presheaf @Etale.{u} aE ∧
          MorphismProperty.presheaf @Surjective.{u} aE ∧
          Flat (yoneda.preimage (aE ≫ p₂)) ∧
          LocallyOfFinitePresentation (yoneda.preimage (aE ≫ p₂)) ∧
          Surjective (yoneda.preimage (aE ≫ p₂))) := by
    intro W g
    let x₀ : P.obj (op W) := yonedaEquiv g
    obtain ⟨c₀, hc₀⟩ := exists_isoClass_eq M mId mComp x₀
    let ptF := pointTrans F.toSchPseudofunctor W c₀.fst
    obtain ⟨S, hS_et⟩ := (isRepresentableWith_iff p).1 hpEt |>.2.2 W ptF
    obtain ⟨S', hS'_surj⟩ := (isRepresentableWith_iff p).1 hpSurj |>.2.2 W ptF
    obtain ⟨πE, hπE_et⟩ := (holdsViaSome_iff_exists S.toBase).1 hS_et
    obtain ⟨πS, hπS_surj⟩ := (holdsViaSome_iff_exists S'.toBase).1 hS'_surj
    obtain ⟨ψ, hψ⟩ := spaceRep_space_iso S S'
    have hπE_surj : Surjective (yoneda.preimage (πE.a ≫ S.toBase)) := by
      constructor
      intro w
      obtain ⟨s, hs⟩ := hπS_surj.surj w
      let hr := πE.isEtaleAtlas.relativelyRepresentable
      let K := hr.pullback (πS.a ≫ ψ.inv)
      let k₁ : K ⟶ πE.U := hr.fst' (πS.a ≫ ψ.inv)
      let k₂ : K ⟶ πS.U := hr.snd (πS.a ≫ ψ.inv)
      have hk₂_surj : Surjective k₂ := πE.isEtaleAtlas.surjective_snd (πS.a ≫ ψ.inv)
      obtain ⟨z, hz⟩ := hk₂_surj.surj s
      refine ⟨k₁ z, ?_⟩
      have hcomm : k₁ ≫ yoneda.preimage (πE.a ≫ S.toBase) =
          k₂ ≫ yoneda.preimage (πS.a ≫ S'.toBase) := by
        apply yoneda.map_injective
        simp only [Functor.map_comp, yoneda.map_preimage, ← Category.assoc]
        calc (yoneda.map k₁ ≫ πE.a) ≫ S.toBase
            = (yoneda.map k₂ ≫ πS.a ≫ ψ.inv) ≫ S.toBase := by
                rw [(hr.isPullback' (πS.a ≫ ψ.inv)).w]
          _ = yoneda.map k₂ ≫ πS.a ≫ (ψ.inv ≫ ψ.hom) ≫ S'.toBase := by
                rw [← hψ]; simp only [Category.assoc]
          _ = (yoneda.map k₂ ≫ πS.a) ≫ S'.toBase := by
                simp only [Iso.inv_hom_id, Category.id_comp, Category.assoc]
      have h1 := congrArg (fun m : K ⟶ W => m z) hcomm
      simpa only [Scheme.Hom.comp_apply, hz, hs] using h1
    have hgs : ∀ (b : Scheme.{u}ᵒᵖ) (s : b.unop ⟶ W),
        g.app b (show (yoneda.obj W).obj b from s) =
          P.map (show op W ⟶ b from s.op) x₀ := fun b s => by
      have h := NatTrans.naturality_apply g (show op W ⟶ b from s.op)
        (show (yoneda.obj W).obj (op W) from 𝟙 W)
      exact (congrArg (g.app b) (Category.comp_id s).symm).trans h
    let k : S.space ⟶ R₀.space :=
      { app := fun b => TypeCat.ofHom fun y =>
          R₀.pointOf (baseChangeToComp p f t c₀ (S.objOf y))
        naturality := fun {b b'} v => by
          apply ConcreteCategory.hom_ext
          intro y
          change R₀.pointOf (baseChangeToComp p f t c₀ (S.objOf (S.space.map v y))) =
            R₀.space.map v (R₀.pointOf (baseChangeToComp p f t c₀ (S.objOf y)))
          rw [← R₀.pointOf_restrict]
          refine (R₀.pointOf_eq_iff).2 ?_
          obtain ⟨e₁⟩ := baseChangeToComp_iso (f := p) (g := f) (t := t) c₀
            ((S.naturality v).app (show ULift.{u + 1} (Discrete (S.space.obj b)) from ⟨⟨y⟩⟩))
          obtain ⟨e₂⟩ := baseChangeToComp_restrict p f t c₀ v (S.objOf y)
          exact ⟨e₁ ≪≫ e₂⟩ }
    have hpb_k : IsPullback k S.toBase φ g := by
      refine IsPullback.of_forall_isPullback_app fun b => ?_
      rw [Types.isPullback_iff]
      refine ⟨?_, ?_, ?_⟩
      · apply ConcreteCategory.hom_ext
        intro y
        change isoClass M mId mComp ((compFibreToBase p f t b).obj
            (R₀.objOf (R₀.pointOf (baseChangeToComp p f t c₀ (S.objOf y))))) =
          g.app b (S.toBase.app b y)
        rw [hgs, ← hc₀, map_isoClass]
        refine (isoClass_eq_iff M mId mComp).2 ?_
        obtain ⟨e₁⟩ := (R₀.pointOf_eq_iff (c := R₀.objOf (R₀.pointOf (baseChangeToComp p f t c₀ (S.objOf y))))
          (d := baseChangeToComp p f t c₀ (S.objOf y))).1 (R₀.pointOf_objOf _)
        obtain ⟨e₂⟩ := compFibreToBase_baseChangeToComp (f := p) (g := f) (t := t) c₀ (S.objOf y)
        exact ⟨(compFibreToBase p f t b).mapIso e₁ ≪≫ e₂⟩
      · rintro y y' ⟨h₁, h₂⟩
        obtain ⟨e⟩ := (R₀.pointOf_eq_iff (c := baseChangeToComp p f t c₀ (S.objOf y))
          (d := baseChangeToComp p f t c₀ (S.objOf y'))).1 h₁
        have hs : (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) b) (S.objOf y).snd =
            (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj W) b) (S.objOf y').snd := by
          simpa only [SpaceRep.toBase_app] using h₂
        have he' : Nonempty (S.objOf y ≅ S.objOf y') := by
          generalize hd : S.objOf y = d at hs e ⊢
          generalize hd' : S.objOf y' = d' at hs e ⊢
          obtain ⟨a, ⟨⟨s⟩⟩, i⟩ := d
          obtain ⟨a', ⟨⟨s'⟩⟩, i'⟩ := d'
          obtain rfl : s = s' := hs
          let cs := (M (show op W ⟶ b from s.op)).obj c₀
          let Gf := (f.app ⟨b⟩).toFunctor
          have hsnd : e.hom.snd = 𝟙 _ := Discrete.hom_eq
          have hw : Gf.map ((p.app ⟨b⟩).toFunctor.map e.hom.fst) ≫ Gf.map i'.hom ≫ cs.iso.hom =
              (Gf.map i.hom ≫ cs.iso.hom) ≫ (t.app ⟨b⟩).toFunctor.map e.hom.snd := e.hom.w
          have hT : (t.app ⟨b⟩).toFunctor.map e.hom.snd = 𝟙 _ :=
            (congrArg (t.app ⟨b⟩).toFunctor.map hsnd).trans (CategoryTheory.Functor.map_id _ _)
          have hw₂ : Gf.map ((p.app ⟨b⟩).toFunctor.map e.hom.fst ≫ i'.hom) = Gf.map i.hom := by
            refine Eq.trans ?_ ((cancel_mono cs.iso.hom).1
              ((Category.assoc _ _ _).trans
                (hw.trans ((congrArg (_ ≫ ·) hT).trans (Category.comp_id _)))))
            exact CategoryTheory.Functor.map_comp Gf
              ((p.app ⟨b⟩).toFunctor.map e.hom.fst) i'.hom
          have : IsGroupoid (F.toSchPseudofunctor.obj ⟨b⟩) := F.isGroupoid b.unop
          let φ₁ : (p.app ⟨b⟩).toFunctor.obj a ⟶ cs.fst :=
            (p.app ⟨b⟩).toFunctor.map e.hom.fst ≫ i'.hom
          let φ₂ : (p.app ⟨b⟩).toFunctor.obj a ⟶ cs.fst := i.hom
          have : IsIso φ₁ := IsGroupoid.all_isIso φ₁
          let x : D b := ⟨(p.app ⟨b⟩).toFunctor.obj a, cs.snd, Gf.mapIso (asIso φ₁) ≪≫ cs.iso⟩
          let m₁ : x ⟶ cs := ⟨φ₁, 𝟙 _, by
            change Gf.map φ₁ ≫ cs.iso.hom =
              (Gf.map φ₁ ≫ cs.iso.hom) ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 _)
            rw [CategoryTheory.Functor.map_id, Category.comp_id]⟩
          let m₂ : x ⟶ cs := ⟨φ₂, 𝟙 _, by
            change Gf.map i.hom ≫ cs.iso.hom =
              (Gf.map ((p.app ⟨b⟩).toFunctor.map e.hom.fst ≫ i'.hom) ≫ cs.iso.hom) ≫
                (t.app ⟨b⟩).toFunctor.map (𝟙 _)
            rw [hw₂, CategoryTheory.Functor.map_id, Category.comp_id]; rfl⟩
          have hfin : φ₁ = φ₂ := congrArg CategoricalPullback.Hom.fst ((hthin b x cs).elim m₁ m₂)
          refine ⟨CategoricalPullback.mkIso ((CategoricalPullback.π₁ _ _).mapIso e) (Iso.refl _) ?_⟩
          refine hfin.trans ((Category.comp_id i.hom).symm.trans ?_)
          exact congrArg (i.hom ≫ ·)
            (CategoryTheory.Functor.map_id (ptF.app ⟨b⟩).toFunctor
              (show (schemeStack W).toSchPseudofunctor.obj ⟨b⟩ from ⟨⟨s⟩⟩)).symm
        have hyy' := (S.pointOf_eq_iff (c := S.objOf y) (d := S.objOf y')).2 he'
        exact (S.pointOf_objOf y).symm.trans (hyy'.trans (S.pointOf_objOf y'))
      · intro ξ s hξs
        have h₀ : isoClass M mId mComp ((compFibreToBase p f t b).obj (R₀.objOf ξ)) =
            isoClass M mId mComp ((M (show op W ⟶ b from s.op)).obj c₀) := by
          rw [← map_isoClass, hc₀, ← hgs b s]
          exact hξs
        obtain ⟨e⟩ := (isoClass_eq_iff M mId mComp).1 h₀
        obtain ⟨d, hd, ⟨i⟩⟩ := exists_baseChangeToComp_iso c₀ (R₀.objOf ξ) s e
        obtain ⟨j⟩ := (S.pointOf_eq_iff (c := S.objOf (S.pointOf d)) (d := d)).1 (S.pointOf_objOf _)
        refine ⟨S.pointOf d, ?_, ?_⟩
        · obtain ⟨j'⟩ := baseChangeToComp_iso (f := p) (g := f) (t := t) c₀ j
          have := (R₀.pointOf_eq_iff (c := baseChangeToComp p f t c₀ (S.objOf (S.pointOf d)))
            (d := R₀.objOf ξ)).2 ⟨j' ≪≫ i⟩
          exact this.trans (R₀.pointOf_objOf ξ)
        · rw [SpaceRep.toBase_app]
          exact (hom_eq (yoneda.obj W) (T := b.unop) j.hom.snd).trans hd
    let A : SchemePresheaf.{u} := pullback aV k
    let p₁ : A ⟶ yoneda.obj V := pullback.fst aV k
    let qA : A ⟶ S.space := pullback.snd aV k
    let p₂ : A ⟶ yoneda.obj W := qA ≫ S.toBase
    have hpb_A : IsPullback p₁ p₂ q g :=
      ((IsPullback.of_hasPullback aV k).flip.paste_horiz hpb_k.flip).flip
    have hA_alg : IsAlgebraicSpace A :=
      isAlgebraicSpace_pullback aV k (IsAlgebraicSpace.yoneda_obj V) S.isAlgebraicSpace
        R₀.isAlgebraicSpace
    let hrV := haV.relativelyRepresentable
    let E : Scheme.{u} := hrV.pullback (πE.a ≫ k)
    let e₁ : E ⟶ V := hrV.fst' (πE.a ≫ k)
    let e₂ : E ⟶ πE.U := hrV.snd (πE.a ≫ k)
    have hpb_E : IsPullback (yoneda.map e₁) (yoneda.map e₂) aV (πE.a ≫ k) :=
      hrV.isPullback' (πE.a ≫ k)
    let aE : yoneda.obj E ⟶ A :=
      pullback.lift (yoneda.map e₁) (yoneda.map e₂ ≫ πE.a) (by
        rw [Category.assoc]; exact hpb_E.w)
    have haE_sq : IsPullback aE (yoneda.map e₂) qA πE.a :=
      IsPullback.of_right (by simpa [aE, p₁] using hpb_E)
        (by simp [aE, qA]) (IsPullback.of_hasPullback aV k)
    have haE : EtaleAtlas aE := etaleAtlas_baseChange haE_sq.flip πE.isEtaleAtlas
    have heq : yoneda.preimage (aE ≫ p₂) = e₂ ≫ yoneda.preimage (πE.a ≫ S.toBase) := by
      apply yoneda.map_injective
      rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage]
      dsimp only [p₂, aE, qA]
      rw [← Category.assoc, pullback.lift_snd, Category.assoc]
    have : Etale e₂ := haV.etale_snd (πE.a ≫ k)
    have : Surjective e₂ := haV.surjective_snd (πE.a ≫ k)
    have : Etale (yoneda.preimage (πE.a ≫ S.toBase)) := hπE_et
    have : Surjective (yoneda.preimage (πE.a ≫ S.toBase)) := hπE_surj
    refine ⟨A, p₁, p₂, hpb_A, (isSheaf_iff_isSheaf_of_type Scheme.fppfTopology A).1 hA_alg.isSheaf,
      E, aE, haE.etale, haE.surjective, ?_, ?_, ?_⟩
    · rw [heq]; infer_instance
    · rw [heq]; infer_instance
    · rw [heq]; infer_instance
  obtain ⟨hDiag, U', aU', hEt', hSurj'⟩ :=
    Stacks04S6Bridge.isAlgebraicSpace_of_flat_surjective_spaceRep_chart P hP_sheaf V q hRep
  exact ⟨(isSheaf_iff_isSheaf_of_type Scheme.fppfTopology P).2 hP_sheaf,
    representableDiagonal_iff_diag.2 hDiag, U', aU', ⟨hEt', hSurj'⟩⟩

end HodgeAtoms.Stack
