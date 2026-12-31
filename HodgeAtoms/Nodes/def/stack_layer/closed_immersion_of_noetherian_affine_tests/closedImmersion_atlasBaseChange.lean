module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.closed_immersion_of_noetherian_affine_tests.stackAtlas_isLocallyNoetherian
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_scheme_base_change
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.snd_comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import Mathlib.AlgebraicGeometry.Cover.Open
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Noetherian

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms

universe u

/-- A morphism `q : F ⟶ h_T` from an algebraic space to a scheme which is a closed
immersion in the presheaf sense after base change along every map of an open cover of
`T` is a closed immersion in the presheaf sense. -/
private theorem atlasPresheafClosed_of_openCover {T : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace F)
    {q : F ⟶ yoneda.obj T} {I : Type u} (U : I → Scheme.{u}) (ι : ∀ i, U i ⟶ T)
    [∀ i, IsOpenImmersion (ι i)]
    (hι : ∀ x : T, ∃ i, x ∈ Set.range (ι i))
    (h : ∀ i, MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
      (Limits.pullback.snd q (yoneda.map (ι i)))) :
    MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q := by
  haveI : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  haveI : MorphismProperty.RespectsIso
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion) :=
    MorphismProperty.relative_respectsIso _
  have hLoc : ∀ e : T, ∃ (V : Scheme.{u}) (v : V ⟶ T),
      IsAffine V ∧ Etale v ∧ e ∈ Set.range v ∧
        ∃ (Z : Scheme.{u}) (f : Z ⟶ V)
          (iso : yoneda.obj Z ≅ Limits.pullback q (yoneda.map v)),
          IsFinite f ∧ iso.hom ≫ Limits.pullback.snd q (yoneda.map v) =
            yoneda.map f := by
    intro e
    obtain ⟨i, z, hiz⟩ := hι e
    obtain ⟨W, hWaff, hzW, -⟩ := AlgebraicGeometry.exists_isAffineOpen_mem_and_subset
      (X := U i) (x := z) (U := ⊤) (by simp)
    have hv0 : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
        (Limits.pullback.snd
          (Limits.pullback.snd q (yoneda.map (ι i))) (yoneda.map W.ι)) :=
      MorphismProperty.pullback_snd _ _ (h i)
    let Wrep := hv0.rep.pullback (𝟙 (yoneda.obj W.toScheme))
    let fW : Wrep ⟶ W.toScheme := hv0.rep.snd _
    have hfWclosed : AlgebraicGeometry.IsClosedImmersion fW := hv0.property_snd _
    have hfWfinite : IsFinite fW := by
      haveI := hfWclosed
      infer_instance
    let isoW : yoneda.obj Wrep ≅ Limits.pullback
        (Limits.pullback.snd q (yoneda.map (ι i))) (yoneda.map W.ι) :=
      (hv0.rep.isPullback _).isoIsPullback _ _ IsPullback.of_id_fst
    have hisoW : isoW.hom ≫ Limits.pullback.snd
        (Limits.pullback.snd q (yoneda.map (ι i))) (yoneda.map W.ι) =
        yoneda.map fW :=
      CategoryTheory.IsPullback.isoIsPullback_hom_snd _ _ _ _
    let hsqpast := (IsPullback.of_hasPullback
      (Limits.pullback.snd q (yoneda.map (ι i))) (yoneda.map W.ι)).paste_horiz
      (IsPullback.of_hasPullback q (yoneda.map (ι i)))
    let φ := hsqpast.isoIsPullback _ _
      (IsPullback.of_hasPullback q (yoneda.map W.ι ≫ yoneda.map (ι i)))
    have hφ : φ.hom ≫ Limits.pullback.snd q
        (yoneda.map W.ι ≫ yoneda.map (ι i)) =
        Limits.pullback.snd
          (Limits.pullback.snd q (yoneda.map (ι i))) (yoneda.map W.ι) :=
      CategoryTheory.IsPullback.isoIsPullback_hom_snd _ _ _ _
    have hcompat : (isoW.trans φ).hom ≫ Limits.pullback.snd q
        (yoneda.map W.ι ≫ yoneda.map (ι i)) = yoneda.map fW := by
      simp only [Iso.trans_hom, Category.assoc]
      rw [hφ]
      exact hisoW
    refine ⟨W.toScheme, W.ι ≫ ι i, hWaff, inferInstance, ?_, ?_⟩
    · refine ⟨⟨z, hzW⟩, ?_⟩
      exact hiz
    · rw [CategoryTheory.Functor.map_comp]
      exact ⟨Wrep, fW, isoW.trans φ, hfWfinite, hcompat⟩
  obtain ⟨Z0, f0, e0, -, he0⟩ :=
    Stack.FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme
      hF q hLoc
  have hpull : ∀ i, AlgebraicGeometry.IsClosedImmersion (Limits.pullback.snd f0 (ι i)) := by
    intro i
    let hA : IsPullback (yoneda.map (Limits.pullback.fst f0 (ι i)))
        (yoneda.map (Limits.pullback.snd f0 (ι i)))
        (yoneda.map f0) (yoneda.map (ι i)) :=
      (IsPullback.of_hasPullback _ _).map yoneda
    let iso1 : yoneda.obj (Limits.pullback f0 (ι i)) ≅
        Limits.pullback (yoneda.map f0) (yoneda.map (ι i)) :=
      hA.isoIsPullback _ _ (IsPullback.of_hasPullback _ _)
    have hiso1 : iso1.hom ≫ Limits.pullback.snd (yoneda.map f0)
        (yoneda.map (ι i)) =
        yoneda.map (Limits.pullback.snd f0 (ι i)) :=
      CategoryTheory.IsPullback.isoIsPullback_hom_snd _ _ _ _
    let h2 : IsPullback
        (Limits.pullback.fst (yoneda.map f0) (yoneda.map (ι i)) ≫ e0.hom)
        (Limits.pullback.snd (yoneda.map f0) (yoneda.map (ι i)))
        q (yoneda.map (ι i)) :=
      (IsPullback.of_hasPullback _ _).of_iso (Iso.refl _) e0 (Iso.refl _) (Iso.refl _)
        (by simp) (by simp)
        (by simp only [Iso.refl_hom, Category.comp_id]; exact he0.symm) (by simp)
    let iso2 : Limits.pullback (yoneda.map f0) (yoneda.map (ι i)) ≅
        Limits.pullback q (yoneda.map (ι i)) :=
      h2.isoIsPullback _ _ (IsPullback.of_hasPullback _ _)
    have hcompat2 : iso2.hom ≫ Limits.pullback.snd q (yoneda.map (ι i)) =
        Limits.pullback.snd (yoneda.map f0) (yoneda.map (ι i)) :=
      CategoryTheory.IsPullback.isoIsPullback_hom_snd _ _ _ _
    let φe := iso1.trans iso2
    have hφe : φe.hom ≫ Limits.pullback.snd q (yoneda.map (ι i)) =
        yoneda.map (Limits.pullback.snd f0 (ι i)) := by
      simp only [φe, Iso.trans_hom, Category.assoc]
      rw [hcompat2]
      exact hiso1
    have hpres : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
        (yoneda.map (Limits.pullback.snd f0 (ι i))) := by
      rw [← hφe]
      exact MorphismProperty.RespectsIso.precomp _ φe.hom _ (h i)
    exact MorphismProperty.of_relative_map hpres
  let 𝒰 : T.OpenCover.{u} :=
    { I₀ := I
      X := U
      f := ι
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨hι, fun i => inferInstance⟩ }
  haveI : IsZariskiLocalAtTarget (@AlgebraicGeometry.IsClosedImmersion) :=
    AlgebraicGeometry.IsClosedImmersion.isZariskiLocalAtTarget
  have hfclosed : AlgebraicGeometry.IsClosedImmersion f0 :=
    IsZariskiLocalAtTarget.of_openCover 𝒰 (fun i => hpull i)
  have hrel : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion (yoneda.map f0) :=
    MorphismProperty.relative_map hfclosed
  have hqeq : e0.inv ≫ yoneda.map f0 = q := by
    rw [← he0, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  rw [← hqeq]
  exact MorphismProperty.RespectsIso.precomp _ e0.inv _ hrel

/-- Transport of a representation with closed-immersion projection across an isomorphism
of the two-fold composite legs and reassociation of the three-fold composite. -/
private theorem atlasSpaceRep_transport {F G P₁ P₃ Q : SchPseudofunctor.{u}}
    {f : F.StrongTrans G} {T : Scheme.{u}}
    (η₁ : (Stack.schemeStack T).toSchPseudofunctor ⟶ P₁)
    (η₂ : P₁ ⟶ Q) (θ : Q ⟶ G)
    (η₃ : (Stack.schemeStack T).toSchPseudofunctor ⟶ P₃)
    (η₄ : P₃ ⟶ Q)
    (e : (η₁ ≫ η₂) ≅ (η₃ ≫ η₄))
    (R : Stack.SpaceRep f (η₁ ≫ η₂ ≫ θ))
    (hP : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase) :
    ∃ R' : Stack.SpaceRep f (η₃ ≫ η₄ ≫ θ),
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R'.toBase :=
  Stack.SpaceRep.iso_congr_point
    (P := fun _ _ q => MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q)
    ((α_ η₁ η₂ θ).symm ≪≫ Bicategory.whiskerRightIso e θ ≪≫ α_ η₃ η₄ θ) R hP

/-- The base change of a morphism to a smooth atlas over a locally Noetherian base, when the
atlas structure map to the base is locally of finite type, is representable by closed
immersions when every affine locally Noetherian test is. -/
@[blueprint "closedImmersion_atlasBaseChange"]
theorem closedImmersion_atlasBaseChange
    {S : Scheme.{u}} [IsLocallyNoetherian S] {Y : Stack.StackOver S}
    {Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Z Y.X)
    (h : ∀ (U : Scheme.{u}) [IsAffine U] [IsLocallyNoetherian U]
        (t : StackInGroupoids.Hom (Stack.schemeStack U) Y.X),
        ∃ P : Stack.SpaceRep f t,
          MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion P.toBase)
    (A : Stack.SmoothAtlas Y.X.toSchPseudofunctor)
    (hLFT : LocallyOfFiniteType (Y.atlasStr A)) :
    Stack.IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map) := by
  haveI : IsLocallyNoetherian A.U := stackAtlas_isLocallyNoetherian A hLFT
  haveI : MorphismProperty.IsStableUnderBaseChange
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion) :=
    MorphismProperty.relative_isStableUnderBaseChange _
  haveI : MorphismProperty.RespectsIso
      (MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion) :=
    MorphismProperty.relative_respectsIso _
  refine ⟨?_, (Stack.schemeStack A.U).isGroupoid, ?_⟩
  · intro T
    exact Stack.twoFibreProduct_isGroupoid.{u, u + 1} f A.map (fun S => Z.isGroupoid S)
      (fun S => (Stack.schemeStack A.U).isGroupoid S) T
  · intro T t
    obtain ⟨α, hα⟩ := Pseudofunctor.exists_eq_ofPresheafMap t
    obtain ⟨q, hq⟩ : ∃ q : T ⟶ A.U, yoneda.map q = α :=
      ⟨yoneda.preimage α, yoneda.map_preimage α⟩
    have ht : t = HodgeAtoms.schemeStackMap q := by
      rw [hα, ← hq]
      rfl
    subst ht
    -- The pullback to `T` of the affine open cover of the atlas scheme.
    let U : A.U.affineOpens → Scheme.{u} := fun i => (q ⁻¹ᵁ i.1).toScheme
    let ι : ∀ i, U i ⟶ T := fun i => (q ⁻¹ᵁ i.1).ι
    let mapW : ∀ i, U i ⟶ i.1.toScheme := fun i => morphismRestrict q i.1
    have hιopen : ∀ i, IsOpenImmersion (ι i) := fun i => inferInstance
    haveI : ∀ i, IsOpenImmersion (ι i) := hιopen
    have hmapι : ∀ i, mapW i ≫ i.1.ι = ι i ≫ q := fun i => morphismRestrict_ι q i.1
    have hmem : ∀ x : T, ∃ i : A.U.affineOpens, x ∈ Set.range (ι i) := by
      intro x
      have hx : q x ∈ (⊤ : A.U.Opens) := trivial
      rw [← AlgebraicGeometry.iSup_affineOpens_eq_top A.U] at hx
      simp only [TopologicalSpace.Opens.mem_iSup] at hx
      obtain ⟨i, hi⟩ := hx
      refine ⟨i, ⟨x, hi⟩, rfl⟩
    -- Representations over the affine atlas charts, from the hypothesis `h`.
    have hrepW : ∀ i : A.U.affineOpens, ∃ R : Stack.SpaceRep f
        ((HodgeAtoms.schemeStackMap i.1.ι).vcomp A.map),
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase := by
      intro i
      haveI : IsAffine i.1.toScheme := i.2
      haveI : IsLocallyNoetherian i.1.toScheme := inferInstance
      exact h i.1.toScheme ((HodgeAtoms.schemeStackMap i.1.ι).vcomp A.map)
    choose RW hRW using hrepW
    -- Representations over the pieces `U i`, by base change along `mapW i`.
    have hrepU : ∀ i, ∃ R : Stack.SpaceRep f
        ((HodgeAtoms.schemeStackMap (ι i)).vcomp ((HodgeAtoms.schemeStackMap q).vcomp A.map)),
        MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase := by
      intro i
      obtain ⟨R0, ⟨e0⟩⟩ := Stack.exists_spaceRep_schemeStackMap_vcomp f
        ((HodgeAtoms.schemeStackMap i.1.ι).vcomp A.map) (RW i) (mapW i)
      have hbase : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
          (Limits.pullback.snd (RW i).toBase (yoneda.map (mapW i))) :=
        MorphismProperty.pullback_snd _ _ (hRW i)
      have hw0 : e0.hom.left ≫ Limits.pullback.snd (RW i).toBase (yoneda.map (mapW i)) =
          R0.toBase := e0.hom.w
      have hclosed0 : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
          R0.toBase := by
        have heq : R0.toBase =
            e0.hom.left ≫ Limits.pullback.snd (RW i).toBase (yoneda.map (mapW i)) := hw0.symm
        rw [heq]
        exact MorphismProperty.RespectsIso.precomp _ e0.hom.left _ hbase
      have w : yoneda.map (mapW i) ≫ yoneda.map i.1.ι =
          yoneda.map (ι i) ≫ yoneda.map q := by
        rw [← CategoryTheory.yoneda.map_comp, ← CategoryTheory.yoneda.map_comp, hmapι i]
      exact atlasSpaceRep_transport (HodgeAtoms.schemeStackMap (mapW i))
        (HodgeAtoms.schemeStackMap i.1.ι) A.map
        (HodgeAtoms.schemeStackMap (ι i)) (HodgeAtoms.schemeStackMap q)
        (Pseudofunctor.ofPresheafMapCompIsoOfEq w) R0 hclosed0
    choose RU hRU using hrepU
    have hq_etale : ∀ i, Stack.IsRepresentableWith (Stack.HoldsViaSome @Etale)
        (HodgeAtoms.schemeStackMap (ι i)) := by
      intro i
      rw [HodgeAtoms.schemeStackMap_def]
      exact Stack.schemeMap_isRepresentableWith (ι i) inferInstance
    have hq_joint : ∀ x : T, ∃ (i : A.U.affineOpens)
        (Rq : Stack.SpaceRep (HodgeAtoms.schemeStackMap (ι i))
          (Pseudofunctor.StrongTrans.id _))
        (y : Stack.Points Rq.space), Stack.Points.map Rq.toBase y =
          Stack.schemePoint T x := by
      intro x
      obtain ⟨i, z, hiz⟩ := hmem x
      obtain ⟨A, -⟩ := (hq_etale i).2.2 T (Pseudofunctor.StrongTrans.id _)
      let a : (Stack.schemeStack (U i)).toSchPseudofunctor.obj ⟨op (U i)⟩ :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (U i)) (op (U i))).symm
          (𝟙 (U i))
      let bobj : (Stack.schemeStack T).toSchPseudofunctor.obj ⟨op (U i)⟩ :=
        ((HodgeAtoms.schemeStackMap (ι i)).app ⟨op (U i)⟩).toFunctor.obj a
      let c : Limits.CategoricalPullback
          ((HodgeAtoms.schemeStackMap (ι i)).app ⟨op (U i)⟩).toFunctor
          ((Pseudofunctor.StrongTrans.id
            (Stack.schemeStack T).toSchPseudofunctor).app ⟨op (U i)⟩).toFunctor :=
        ⟨a, bobj, Iso.refl _⟩
      let s : A.space.obj (op (U i)) := A.pointOf c
      let φ : yoneda.obj (U i) ⟶ A.space := yonedaEquiv.symm s
      have hcomp : φ ≫ A.toBase = yoneda.map (ι i) := by
        apply yonedaEquiv.injective
        rw [CategoryTheory.yonedaEquiv_comp, CategoryTheory.yonedaEquiv_yoneda_map]
        have hφ : yonedaEquiv φ = s := yonedaEquiv.apply_symm_apply s
        rw [hφ, A.toBase_app]
        obtain ⟨e⟩ := (A.pointOf_eq_iff).mp (A.pointOf_objOf s)
        have h1 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op (U i))
            (A.objOf s).snd =
            Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op (U i)) c.snd :=
          Pseudofunctor.ofPresheaf.eq_of_hom e.hom.snd
        rw [h1]
        have h2 := Stack.schemeStackMap_app_obj_point (ι i)
          (b := op (U i)) (ψ := 𝟙 (U i))
        simp only [Category.id_comp] at h2
        have h3 : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op (U i)) c.snd =
            ι i := by
          have hc : c.snd = bobj := rfl
          rw [hc]
          exact congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op (U i))) h2
        exact h3
      refine ⟨i, A, Stack.Points.map φ (Stack.schemePoint (U i) z), ?_⟩
      rw [← Stack.pointsMap_comp, hcomp, Stack.schemePoint_map, hiz]
    obtain ⟨R⟩ := Stack.spaceRep_descends_etale_local f
      ((HodgeAtoms.schemeStackMap q).vcomp A.map) U
      (fun i => HodgeAtoms.schemeStackMap (ι i)) hq_etale hq_joint (fun i => ⟨RU i⟩)
    have hRclosed : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
        R.toBase := by
      apply atlasPresheafClosed_of_openCover R.isAlgebraicSpace U ι hmem
      intro i
      obtain ⟨Rpull, ⟨epull⟩⟩ := Stack.exists_spaceRep_schemeStackMap_vcomp f
        ((HodgeAtoms.schemeStackMap q).vcomp A.map) R (ι i)
      obtain ⟨e, he⟩ := Stack.space_representation_iso_over_base Rpull (RU i)
      have hclosedPull : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion
          Rpull.toBase :=
        he ▸ MorphismProperty.RespectsIso.precomp _ e.hom _ (hRU i)
      have hw : epull.hom.left ≫ Limits.pullback.snd R.toBase (yoneda.map (ι i)) =
          Rpull.toBase := epull.hom.w
      have hcomp : epull.inv.left ≫ epull.hom.left = 𝟙 _ :=
        congrArg CommaMorphism.left epull.inv_hom_id
      have heq2 : Limits.pullback.snd R.toBase (yoneda.map (ι i)) =
          epull.inv.left ≫ Rpull.toBase := by
        calc Limits.pullback.snd R.toBase (yoneda.map (ι i))
            = epull.inv.left ≫ (epull.hom.left ≫
                Limits.pullback.snd R.toBase (yoneda.map (ι i))) := by
              rw [← Category.assoc, hcomp, Category.id_comp]
          _ = epull.inv.left ≫ Rpull.toBase := by rw [hw]
      rw [heq2]
      exact MorphismProperty.RespectsIso.precomp _ epull.inv.left _ hclosedPull
    -- Transport the representation along the pasting equivalence to the second projection.
    let πH := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map
    let F (b : Scheme.{u}ᵒᵖ) :=
      Stack.twoFibreProductSndComparisonFunctor f A.map (HodgeAtoms.schemeStackMap q) b
    have hnatF : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
        ((TauCeti.Stack.twoFiberProduct.{u + 1, u} f
          ((HodgeAtoms.schemeStackMap q).vcomp A.map)).map u.toLoc).toFunctor ⋙ F b' ≅
          F b ⋙ ((TauCeti.Stack.twoFiberProduct.{u + 1, u} πH
            (HodgeAtoms.schemeStackMap q)).map u.toLoc).toFunctor :=
      Stack.twoFibreProductSndComparisonFunctor_naturality f A.map
        (HodgeAtoms.schemeStackMap q)
    let R' : Stack.SpaceRep πH (HodgeAtoms.schemeStackMap q) :=
      { space := R.space
        isAlgebraicSpace := R.isAlgebraicSpace
        equiv := fun b => R.equiv b ⋙ F b
        isEquivalence := fun b => by
          let := R.isEquivalence b
          have : (F b).IsEquivalence :=
            Stack.twoFibreProductSndComparisonFunctor_isEquivalence f A.map
              (HodgeAtoms.schemeStackMap q) b
          exact CategoryTheory.Functor.isEquivalence_trans _ _
        naturality := fun {b b'} u =>
          (CategoryTheory.Functor.associator _ _ _).symm ≪≫
            CategoryTheory.Functor.isoWhiskerRight (R.naturality u) (F b') ≪≫
            CategoryTheory.Functor.associator _ _ _ ≪≫
            CategoryTheory.Functor.isoWhiskerLeft (R.equiv b) (hnatF u) ≪≫
            (CategoryTheory.Functor.associator _ _ _).symm }
    have htoBase : R'.toBase = R.toBase := by
      ext b x
      show R'.toBase.app b x = R.toBase.app b x
      rw [Stack.SpaceRep.toBase_app R' b x, Stack.SpaceRep.toBase_app R b x]
      exact congrArg _ (Stack.twoFibreProductSndComparisonFunctor_obj_snd f A.map
        (HodgeAtoms.schemeStackMap q) b _)
    refine ⟨R', ?_⟩
    rw [htoBase]
    exact hRclosed

end HodgeAtoms



