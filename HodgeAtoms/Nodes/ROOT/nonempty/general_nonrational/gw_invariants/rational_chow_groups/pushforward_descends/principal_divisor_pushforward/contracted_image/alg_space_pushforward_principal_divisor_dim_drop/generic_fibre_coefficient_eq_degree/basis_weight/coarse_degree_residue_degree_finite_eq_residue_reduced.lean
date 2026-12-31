module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_fst_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre
import StacksFrontier.AlgebraicGeometry.Descent.SchemeProperty.Reduced
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private lemma presheaf_comp_iso {P : MorphismProperty Scheme.{u}}
    {A B C : SchemePresheaf.{u}} (f : A ⟶ B) (e : B ≅ C)
    (hf : P.presheaf f) : P.presheaf (f ≫ e.hom) := by
  refine ⟨fun {Z} g => ?_, fun {Z W} g fst snd hpb => ?_⟩
  · obtain ⟨W, snd, fst, hpb⟩ := hf.1 (g ≫ e.inv)
    refine ⟨W, snd, fst, ?_⟩
    have hpb' : IsPullback fst (yoneda.map snd) f (g ≫ e.inv) := hpb
    refine ⟨⟨by simpa [Category.assoc] using congrArg (· ≫ e.hom) hpb'.w⟩,
      ⟨PullbackCone.IsLimit.mk _
        (fun s => hpb'.isLimit.lift (PullbackCone.mk s.fst s.snd
          (by simpa [Category.assoc] using congrArg (· ≫ e.inv) s.condition)))
        (fun s => hpb'.isLimit.fac _ WalkingCospan.left)
        (fun s => hpb'.isLimit.fac _ WalkingCospan.right)
        (fun s m hm1 hm2 => hpb'.isLimit.uniq
          (PullbackCone.mk s.fst s.snd
            (by simpa [Category.assoc] using congrArg (· ≫ e.inv) s.condition))
          m (fun j => by
            cases j with
            | none =>
              have hwl : hpb'.cone.π.app none = fst ≫ f :=
                (hpb'.cone.w WalkingCospan.Hom.inl).symm
              change m ≫ hpb'.cone.π.app none = s.fst ≫ f
              rw [hwl, ← Category.assoc, hm1]
            | some j => cases j with
              | left => exact hm1
              | right => exact hm2))⟩⟩
  · refine hf.2 (g ≫ e.inv) fst snd ?_
    refine ⟨⟨by simpa [Category.assoc] using congrArg (· ≫ e.inv) hpb.w⟩,
      ⟨PullbackCone.IsLimit.mk _
        (fun s => hpb.isLimit.lift (PullbackCone.mk s.fst s.snd
          (by simpa [Category.assoc] using congrArg (· ≫ e.hom) s.condition)))
        (fun s => hpb.isLimit.fac _ WalkingCospan.left)
        (fun s => hpb.isLimit.fac _ WalkingCospan.right)
        (fun s m hm1 hm2 => hpb.isLimit.uniq
          (PullbackCone.mk s.fst s.snd
            (by simpa [Category.assoc] using congrArg (· ≫ e.hom) s.condition))
          m (fun j => by
            cases j with
            | none =>
              have hwl : hpb.cone.π.app none = fst ≫ f ≫ e.hom :=
                (hpb.cone.w WalkingCospan.Hom.inl).symm
              change m ≫ hpb.cone.π.app none = s.fst ≫ f ≫ e.hom
              rw [hwl, ← Category.assoc, hm1]
            | some j => cases j with
              | left => exact hm1
              | right => exact hm2))⟩⟩

private noncomputable def spaceRep_space_iso {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {Z : Scheme.{u}} {t : (schemeStack Z).toSchPseudofunctor.StrongTrans G}
    (R₁ R₂ : SpaceRep f t) :
    { α : R₁.space ≅ R₂.space // α.hom ≫ R₂.toBase = R₁.toBase } := by
  let f_to : R₁.space ⟶ R₂.space :=
    { app := fun b => TypeCat.ofHom fun y => R₂.pointOf (R₁.objOf y)
      naturality := fun {b b'} w => by
        ext y
        have n₁ : R₁.objOf (R₁.space.map w y) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t w).obj (R₁.objOf y) :=
          (R₁.naturality w).app (ULift.up (Discrete.mk y))
        exact ((R₂.pointOf_eq_iff).mpr ⟨n₁⟩).trans (R₂.pointOf_restrict w (R₁.objOf y)) }
  let f_inv : R₂.space ⟶ R₁.space :=
    { app := fun b => TypeCat.ofHom fun y => R₁.pointOf (R₂.objOf y)
      naturality := fun {b b'} w => by
        ext y
        have n₂ : R₂.objOf (R₂.space.map w y) ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f t w).obj (R₂.objOf y) :=
          (R₂.naturality w).app (ULift.up (Discrete.mk y))
        exact ((R₁.pointOf_eq_iff).mpr ⟨n₂⟩).trans (R₁.pointOf_restrict w (R₂.objOf y)) }
  have h1 : f_to ≫ f_inv = 𝟙 R₁.space := by
    ext b y
    have h := R₂.objOf_pointOf_iso (R₁.objOf y)
    exact ((R₁.pointOf_eq_iff).mpr h).trans (R₁.pointOf_objOf y)
  have h2 : f_inv ≫ f_to = 𝟙 R₂.space := by
    ext b y
    have h := R₁.objOf_pointOf_iso (R₂.objOf y)
    exact ((R₂.pointOf_eq_iff).mpr h).trans (R₂.pointOf_objOf y)
  refine ⟨⟨f_to, f_inv, h1, h2⟩, ?_⟩
  ext b y
  change R₂.toBase.app b (R₂.pointOf (R₁.objOf y)) = R₁.toBase.app b y
  rw [R₂.toBase_pointOf, ← R₁.toBase_pointOf (R₁.objOf y), R₁.pointOf_objOf]

private lemma spaceRep_fiber_jointly_injective
    {K : Type u} [Field K]
    (M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    {D_st : StackInGroupoids.{u}}
    (pD : StackInGroupoids.Hom D_st (StackOver.ofAlgSpace M₂).X)
    {η : Scheme.{u}} (tBase_pre : yoneda.obj η ⟶ M₂.left.obj)
    (Q : SpaceRep pD (HodgeAtoms.Stack.ofPresheafHom tBase_pre))
    (T : Scheme.{u}) (eT : yoneda.obj T ≅ Q.space)
    (U_D : Scheme.{u}) (p_U : StackInGroupoids.Hom (schemeStack U_D) D_st)
    (R_et : SpaceRep p_U
      ((StackInGroupoids.yonedaEquiv T D_st).inverse.obj
        (Q.objOf (eT.hom.app (op T) (𝟙 T))).fst))
    {b : Scheme.{u}ᵒᵖ} (y₁ y₂ : R_et.space.obj b)
    (hu : R_et.toSource.app b y₁ = R_et.toSource.app b y₂)
    (hs : Q.toBase.app b (eT.hom.app b (R_et.toBase.app b y₁)) =
          Q.toBase.app b (eT.hom.app b (R_et.toBase.app b y₂))) :
    y₁ = y₂ := by
  let tBase : (schemeStack η).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom tBase_pre
  let tT : (schemeStack T).toSchPseudofunctor.StrongTrans D_st.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv T D_st).inverse.obj (Q.objOf (eT.hom.app (op T) (𝟙 T))).fst
  have hAlgHomSub : ∀ {x y : (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor.obj ⟨b⟩}
      (f g : x ⟶ y), f = g := fun _ _ => Discrete.hom_eq
  have hQ_fst_iso : ∀ (v : b.unop ⟶ T),
      Nonempty ((Q.objOf (eT.hom.app b v)).fst ≅ (tT.app ⟨b⟩).toFunctor.obj (schemePt v)) :=
    fun v => ⟨(Q.objOf_fst_pullback_iso eT v).some ≪≫ eqToIso (by rw [schemePt_eq_mk v]; rfl)⟩
  let c₁ := R_et.objOf y₁
  let c₂ := R_et.objOf y₂
  have hfst_eq : c₁.fst = c₂.fst := by
    rw [R_et.objOf_fst, R_et.objOf_fst]
    exact schemePt_ext hu
  let v₁ := R_et.toBase.app b y₁
  let v₂ := R_et.toBase.app b y₂
  let hqv_iso : Q.objOf (eT.hom.app b v₁) ≅ Q.objOf (eT.hom.app b v₂) :=
    let hq1 := (hQ_fst_iso v₁).some
    let hq2 := (hQ_fst_iso v₂).some
    let hfst_q : (Q.objOf (eT.hom.app b v₁)).fst ≅ (Q.objOf (eT.hom.app b v₂)).fst :=
      hq1 ≪≫ eqToIso (congrArg (tT.app ⟨b⟩).toFunctor.obj (R_et.objOf_snd _).symm) ≪≫
        c₁.iso.symm ≪≫ eqToIso (congrArg (p_U.app ⟨b⟩).toFunctor.obj hfst_eq) ≪≫
        c₂.iso ≪≫ eqToIso (congrArg (tT.app ⟨b⟩).toFunctor.obj (R_et.objOf_snd _)) ≪≫
        hq2.symm
    have hsnd_q : (Q.objOf (eT.hom.app b v₁)).snd = (Q.objOf (eT.hom.app b v₂)).snd := by
      rw [Q.objOf_snd, Q.objOf_snd]
      exact schemePt_ext hs
    { hom := ⟨hfst_q.hom, eqToHom hsnd_q, hAlgHomSub _ _⟩
      inv := ⟨hfst_q.inv, eqToHom hsnd_q.symm, hAlgHomSub _ _⟩
      hom_inv_id := CategoricalPullback.Hom.ext hfst_q.hom_inv_id (by simp)
      inv_hom_id := CategoricalPullback.Hom.ext hfst_q.inv_hom_id (by simp) }
  have hv_eq : v₁ = v₂ := by
    have h1 : Q.pointOf (Q.objOf (eT.hom.app b v₁)) = Q.pointOf (Q.objOf (eT.hom.app b v₂)) :=
      (Q.pointOf_eq_iff).mpr ⟨hqv_iso⟩
    rw [Q.pointOf_objOf, Q.pointOf_objOf] at h1
    have := congrArg (eT.inv.app b) h1
    simpa using this
  have hsnd_eq : c₁.snd = c₂.snd := by
    rw [R_et.objOf_snd, R_et.objOf_snd]
    exact schemePt_ext hv_eq
  have hcomm_iso : (p_U.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) ≫ c₂.iso.hom =
      c₁.iso.hom ≫ (tT.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq) := by
    let _ : (Q.equiv b).IsEquivalence := Q.isEquivalence b
    have huniq : hqv_iso.hom = eqToHom (congrArg (fun v => Q.objOf (eT.hom.app b v)) hv_eq) := by
      apply (Q.equiv b).asEquivalence.inverse.map_injective
      exact Subsingleton.elim _ _
    have heqToFst : ∀ {x y : CategoricalPullback (pD.app ⟨b⟩).toFunctor (tBase.app ⟨b⟩).toFunctor}
        (h : x = y), (eqToHom h).fst = eqToHom (congrArg CategoricalPullback.fst h) :=
      fun h => by subst h; rfl
    have hfst_uniq : hqv_iso.hom.fst =
        eqToHom (congrArg (fun v => (Q.objOf (eT.hom.app b v)).fst) hv_eq) :=
      (congrArg CategoricalPullback.Hom.fst huniq).trans (heqToFst _)
    have hq_eq_aux : ∀ (u₁ u₂ : b.unop ⟶ T) (h : u₁ = u₂),
        (hQ_fst_iso u₁).some.hom ≫
          (tT.app ⟨b⟩).toFunctor.map (eqToHom (schemePt_ext h)) =
        eqToHom (congrArg (fun v => (Q.objOf (eT.hom.app b v)).fst) h) ≫
          (hQ_fst_iso u₂).some.hom := by
      intro u₁ u₂ h
      subst h
      simp
    have hq_eq := hq_eq_aux v₁ v₂ hv_eq
    have hdef : hqv_iso.hom.fst =
        (hQ_fst_iso v₁).some.hom ≫
          eqToHom (congrArg (tT.app ⟨b⟩).toFunctor.obj (R_et.objOf_snd _).symm) ≫
          c₁.iso.inv ≫ eqToHom (congrArg (p_U.app ⟨b⟩).toFunctor.obj hfst_eq) ≫
          c₂.iso.hom ≫ eqToHom (congrArg (tT.app ⟨b⟩).toFunctor.obj (R_et.objOf_snd _)) ≫
          (hQ_fst_iso v₂).some.inv := by
      simp only [hqv_iso, Iso.trans_hom, Iso.symm_hom, eqToIso.hom]
    have hstep1 : eqToHom (congrArg (tT.app ⟨b⟩).toFunctor.obj (R_et.objOf_snd _).symm) ≫
          c₁.iso.inv ≫ eqToHom (congrArg (p_U.app ⟨b⟩).toFunctor.obj hfst_eq) ≫
          c₂.iso.hom ≫ eqToHom (congrArg (tT.app ⟨b⟩).toFunctor.obj (R_et.objOf_snd _)) =
        (tT.app ⟨b⟩).toFunctor.map (eqToHom (schemePt_ext hv_eq)) := by
      have := hdef.symm.trans hfst_uniq
      have h1 := congrArg (fun k => (hQ_fst_iso v₁).some.inv ≫ k ≫ (hQ_fst_iso v₂).some.hom) this
      have h2 := congrArg (fun k => (hQ_fst_iso v₁).some.inv ≫ k) hq_eq
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] at h1 h2
      exact h1.trans h2.symm
    have hstep2 : c₁.iso.inv ≫ (p_U.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) ≫ c₂.iso.hom =
        (tT.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq) := by
      have hs1 := R_et.objOf_snd y₁
      have hs2 := R_et.objOf_snd y₂
      have h := congrArg (fun k =>
        eqToHom (congrArg (tT.app ⟨b⟩).toFunctor.obj hs1) ≫ k ≫
        eqToHom (congrArg (tT.app ⟨b⟩).toFunctor.obj hs2.symm)) hstep1
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] at h
      have hmap_eq : eqToHom (congrArg (tT.app ⟨b⟩).toFunctor.obj hs1) ≫
          (tT.app ⟨b⟩).toFunctor.map (eqToHom (schemePt_ext hv_eq)) ≫
          eqToHom (congrArg (tT.app ⟨b⟩).toFunctor.obj hs2.symm) =
        (tT.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq) := by
        simp only [eqToHom_map (tT.app ⟨b⟩).toFunctor, eqToHom_trans]
      have hmap_fst : eqToHom (congrArg (p_U.app ⟨b⟩).toFunctor.obj hfst_eq) =
          (p_U.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq) :=
        (eqToHom_map (p_U.app ⟨b⟩).toFunctor hfst_eq).symm
      rw [hmap_eq, hmap_fst] at h
      exact h
    have hfinal := congrArg (fun k => c₁.iso.hom ≫ k) hstep2
    dsimp only at hfinal
    simp only [Iso.hom_inv_id_assoc] at hfinal
    exact hfinal
  have hcomm_inv : (p_U.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq.symm) ≫ c₁.iso.hom =
      c₂.iso.hom ≫ (tT.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq.symm) := by
    have h := congrArg (fun k => (p_U.app ⟨b⟩).toFunctor.map (eqToHom hfst_eq.symm) ≫ k ≫
      (tT.app ⟨b⟩).toFunctor.map (eqToHom hsnd_eq.symm)) hcomm_iso
    dsimp only at h
    simp only [Category.assoc] at h
    rw [← Functor.map_comp_assoc, eqToHom_trans, eqToHom_refl,
      CategoryTheory.Functor.map_id, Category.id_comp, ← Functor.map_comp, eqToHom_trans,
      eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] at h
    exact h.symm
  have : Nonempty (c₁ ≅ c₂) :=
    ⟨{ hom := ⟨eqToHom hfst_eq, eqToHom hsnd_eq, hcomm_iso⟩
       inv := ⟨eqToHom hfst_eq.symm, eqToHom hsnd_eq.symm, hcomm_inv⟩
       hom_inv_id := CategoricalPullback.Hom.ext
         (show eqToHom hfst_eq ≫ eqToHom hfst_eq.symm = 𝟙 _ by simp)
         (show eqToHom hsnd_eq ≫ eqToHom hsnd_eq.symm = 𝟙 _ by simp)
       inv_hom_id := CategoricalPullback.Hom.ext
         (show eqToHom hfst_eq.symm ≫ eqToHom hfst_eq = 𝟙 _ by simp)
         (show eqToHom hsnd_eq.symm ≫ eqToHom hsnd_eq = 𝟙 _ by simp) }⟩
  have hpt := (R_et.pointOf_eq_iff).mpr this
  rw [R_et.pointOf_objOf, R_et.pointOf_objOf] at hpt
  exact hpt

private lemma spaceRep_fiber_iso
    {K : Type u} [Field K]
    (M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    {B η : Scheme.{u}} (b_η : η ⟶ B) (jB : yoneda.obj B ⟶ M₂.left.obj)
    {D_st : StackInGroupoids.{u}}
    (pD : StackInGroupoids.Hom D_st (StackOver.ofAlgSpace M₂).X)
    (Q : SpaceRep pD (HodgeAtoms.Stack.ofPresheafHom (yoneda.map b_η ≫ jB)))
    (T : Scheme.{u}) (eT : yoneda.obj T ≅ Q.space)
    (U_D : Scheme.{u}) (p_U : StackInGroupoids.Hom (schemeStack U_D) D_st)
    (R_et : SpaceRep p_U
      ((StackInGroupoids.yonedaEquiv T D_st).inverse.obj
        (Q.objOf (eT.hom.app (op T) (𝟙 T))).fst))
    (qU : yoneda.obj U_D ⟶ M₂.left.obj)
    (hqU : ∀ {b : Scheme.{u}ᵒᵖ} (u : b.unop ⟶ U_D),
      qU.app b u = ((pD.app ⟨b⟩).toFunctor.obj ((p_U.app ⟨b⟩).toFunctor.obj (schemePt u))).down.as)
    (U_B : Scheme.{u}) (j_UB : U_B ⟶ U_D) (f_B_pre : yoneda.obj U_B ⟶ yoneda.obj B)
    (hpb_UB : IsPullback f_B_pre (yoneda.map j_UB) jB qU) :
    Nonempty (R_et.space ≅ yoneda.obj (pullback (yoneda.preimage f_B_pre) b_η)) := by
  let tBase : (schemeStack η).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map b_η ≫ jB)
  let tT : (schemeStack T).toSchPseudofunctor.StrongTrans D_st.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv T D_st).inverse.obj (Q.objOf (eT.hom.app (op T) (𝟙 T))).fst
  let f_B : U_B ⟶ B := yoneda.preimage f_B_pre
  let W_fib : Scheme.{u} := pullback f_B b_η
  have hAlgEq : ∀ {b : Scheme.{u}ᵒᵖ}
      {x y : (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor.obj ⟨b⟩},
      (x ≅ y) → x.down.as = y.down.as := fun iso => Discrete.eq_of_hom iso.hom
  let toU_D : R_et.space ⟶ yoneda.obj U_D := R_et.toSource
  let toEta : R_et.space ⟶ yoneda.obj η := R_et.toBase ≫ eT.hom ≫ Q.toBase
  have hcomm : toU_D ≫ qU = toEta ≫ yoneda.map b_η ≫ jB := by
    ext b y
    let c := R_et.objOf y
    let u : b.unop ⟶ U_D := R_et.toSource.app b y
    let v : b.unop ⟶ T := R_et.toBase.app b y
    let qv := Q.objOf (eT.hom.app b v)
    have hfst : c.fst = schemePt u := R_et.objOf_fst y
    have hsnd : c.snd = schemePt v := R_et.objOf_snd y
    have hqsnd : qv.snd = schemePt (Q.toBase.app b (eT.hom.app b v)) :=
      Q.objOf_snd (eT.hom.app b v)
    have h1 : (p_U.app ⟨b⟩).toFunctor.obj (schemePt u) ≅ qv.fst :=
      eqToIso (congrArg (p_U.app ⟨b⟩).toFunctor.obj hfst.symm) ≪≫
        c.iso ≪≫
        eqToIso (congrArg (tT.app ⟨b⟩).toFunctor.obj hsnd) ≪≫
        ((Q.objOf_fst_pullback_iso eT v).some ≪≫ eqToIso (by rw [schemePt_eq_mk v]; rfl)).symm
    have h2 : (pD.app ⟨b⟩).toFunctor.obj
          ((p_U.app ⟨b⟩).toFunctor.obj (schemePt u)) ≅
        (tBase.app ⟨b⟩).toFunctor.obj
          (schemePt (Q.toBase.app b (eT.hom.app b v))) :=
      (pD.app ⟨b⟩).toFunctor.mapIso h1 ≪≫ qv.iso ≪≫
        eqToIso (congrArg (tBase.app ⟨b⟩).toFunctor.obj hqsnd)
    have heq := hAlgEq h2
    rw [← hqU u] at heq
    exact heq.trans (by
      have ht : ((tBase.app ⟨b⟩).toFunctor.obj
          (schemePt (Q.toBase.app b (eT.hom.app b v)))).down.as =
        jB.app b (Q.toBase.app b (eT.hom.app b v) ≫ b_η) := by
        rw [schemePt_eq_mk]
        rfl
      exact ht)
  let toU_B : R_et.space ⟶ yoneda.obj U_B :=
    hpb_UB.lift (toEta ≫ yoneda.map b_η) toU_D hcomm.symm
  have htoUB_j : toU_B ≫ yoneda.map j_UB = toU_D := hpb_UB.lift_snd _ _ _
  have htoUB_f : toU_B ≫ yoneda.map f_B = toEta ≫ yoneda.map b_η := by
    have hf : yoneda.map f_B = f_B_pre := yoneda.map_preimage f_B_pre
    rw [hf]
    exact hpb_UB.lift_fst _ _ _
  have hWpb : IsPullback (yoneda.map (pullback.fst f_B b_η))
      (yoneda.map (pullback.snd f_B b_η))
      (yoneda.map f_B) (yoneda.map b_η) :=
    (IsPullback.of_hasPullback f_B b_η).map yoneda
  let fwd : R_et.space ⟶ yoneda.obj W_fib := hWpb.lift toU_B toEta htoUB_f
  have hfwd_ι : fwd ≫ yoneda.map (pullback.fst f_B b_η) = toU_B := hWpb.lift_fst _ _ _
  have hfwd_η : fwd ≫ yoneda.map (pullback.snd f_B b_η) = toEta := hWpb.lift_snd _ _ _
  let u₀ : W_fib ⟶ U_D := pullback.fst f_B b_η ≫ j_UB
  let s₀ : W_fib ⟶ η := pullback.snd f_B b_η
  have hM2_0 : qU.app (op W_fib) u₀ = jB.app (op W_fib) (s₀ ≫ b_η) := by
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app hpb_UB.w (op W_fib))
      (pullback.fst f_B b_η)
    have hf : f_B_pre = yoneda.map f_B := (yoneda.map_preimage f_B_pre).symm
    rw [hf] at hw
    have hw' : jB.app (op W_fib) (pullback.fst f_B b_η ≫ f_B) = qU.app (op W_fib) u₀ := hw
    rw [pullback.condition] at hw'
    exact hw'.symm
  let objM2_0 : (pD.app ⟨op W_fib⟩).toFunctor.obj
        ((p_U.app ⟨op W_fib⟩).toFunctor.obj (schemePt u₀)) ≅
      (tBase.app ⟨op W_fib⟩).toFunctor.obj (schemePt s₀) :=
    eqToIso (by
      have h1 := hqU (b := op W_fib) u₀
      have ht : ((tBase.app ⟨op W_fib⟩).toFunctor.obj (schemePt s₀)).down.as =
          jB.app (op W_fib) (s₀ ≫ b_η) := by
        rw [schemePt_eq_mk (d := op W_fib) s₀]
        rfl
      have h2 : ((pD.app ⟨op W_fib⟩).toFunctor.obj
          ((p_U.app ⟨op W_fib⟩).toFunctor.obj (schemePt u₀))).down.as =
        ((tBase.app ⟨op W_fib⟩).toFunctor.obj (schemePt s₀)).down.as := by
        rw [← h1, hM2_0, ht]
      exact congrArg (fun x => ULift.up (Discrete.mk x)) h2)
  let qObj₀ : CategoricalPullback (pD.app ⟨op W_fib⟩).toFunctor (tBase.app ⟨op W_fib⟩).toFunctor :=
    ⟨(p_U.app ⟨op W_fib⟩).toFunctor.obj (schemePt u₀), schemePt s₀, objM2_0⟩
  let v₀ : W_fib ⟶ T := eT.inv.app (op W_fib) (Q.pointOf qObj₀)
  have hv₀_eq : eT.hom.app (op W_fib) v₀ = Q.pointOf qObj₀ := by simp [v₀]
  have hqv₀_iso : Q.objOf (eT.hom.app (op W_fib) v₀) ≅ qObj₀ := by
    rw [hv₀_eq]
    exact (Q.objOf_pointOf_iso qObj₀).some
  have hqv₀_fst : qObj₀.fst ≅ (Q.objOf (eT.hom.app (op W_fib) v₀)).fst :=
    { hom := hqv₀_iso.inv.fst
      inv := hqv₀_iso.hom.fst
      hom_inv_id := congrArg CategoricalPullback.Hom.fst hqv₀_iso.inv_hom_id
      inv_hom_id := congrArg CategoricalPullback.Hom.fst hqv₀_iso.hom_inv_id }
  let rObj₀ : CategoricalPullback (p_U.app ⟨op W_fib⟩).toFunctor (tT.app ⟨op W_fib⟩).toFunctor :=
    ⟨schemePt u₀, schemePt v₀,
      hqv₀_fst ≪≫ (Q.objOf_fst_pullback_iso eT v₀).some ≪≫
        eqToIso (by rw [schemePt_eq_mk (d := op W_fib) v₀]; rfl)⟩
  let bwd : yoneda.obj W_fib ⟶ R_et.space := yonedaEquiv.symm (R_et.pointOf rObj₀)
  have hbwd_toU : bwd ≫ toU_D = yoneda.map u₀ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (R_et.toSource_pointOf rObj₀).trans (objEquiv_schemePt (d := op W_fib) u₀)
  have hbwd_toBase : bwd ≫ R_et.toBase = yoneda.map v₀ := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (R_et.toBase_pointOf rObj₀).trans (objEquiv_schemePt (d := op W_fib) v₀)
  have hbwd_toEta : bwd ≫ toEta = yoneda.map s₀ := by
    change (bwd ≫ R_et.toBase) ≫ eT.hom ≫ Q.toBase = yoneda.map s₀
    rw [hbwd_toBase]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp]
    change Q.toBase.app (op W_fib) (eT.hom.app (op W_fib) v₀) = s₀
    rw [hv₀_eq]
    exact (Q.toBase_pointOf qObj₀).trans (objEquiv_schemePt (d := op W_fib) s₀)
  have hinv_hom : bwd ≫ fwd = 𝟙 (yoneda.obj W_fib) := by
    apply hWpb.hom_ext
    · rw [Category.assoc, hfwd_ι, Category.id_comp]
      apply hpb_UB.hom_ext
      · have hf : f_B_pre = yoneda.map f_B := (yoneda.map_preimage f_B_pre).symm
        rw [Category.assoc, hf, htoUB_f]
        change (bwd ≫ toEta) ≫ yoneda.map b_η =
          yoneda.map (pullback.fst f_B b_η) ≫ yoneda.map f_B
        rw [hbwd_toEta, ← Functor.map_comp, ← Functor.map_comp, pullback.condition]
      · rw [Category.assoc, htoUB_j, hbwd_toU]
        exact (Functor.map_comp yoneda _ _).symm
    · rw [Category.assoc, hfwd_η, Category.id_comp, hbwd_toEta]
  have hhom_inv : fwd ≫ bwd = 𝟙 R_et.space := by
    ext b y
    have hy_u : toU_D.app b (bwd.app b (fwd.app b y)) = toU_D.app b y := by
      have h : (fwd ≫ bwd) ≫ toU_D = toU_D := by
        rw [Category.assoc, hbwd_toU]
        change fwd ≫ yoneda.map (pullback.fst f_B b_η ≫ j_UB) = toU_D
        rw [Functor.map_comp, ← Category.assoc, hfwd_ι, htoUB_j]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h b) y
    have hy_s : toEta.app b (bwd.app b (fwd.app b y)) = toEta.app b y := by
      have h : (fwd ≫ bwd) ≫ toEta = toEta := by
        rw [Category.assoc, hbwd_toEta, hfwd_η]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h b) y
    exact spaceRep_fiber_jointly_injective M₂ pD (yoneda.map b_η ≫ jB) Q T eT U_D p_U R_et
      (bwd.app b (fwd.app b y)) y hy_u hy_s
  exact ⟨⟨fwd, bwd, hhom_inv, hinv_hom⟩⟩

/-- Pulling back an integral closed substack `D` along a morphism `q : S ⟶ M₂`
to an algebraic space `M₂` over the generic point `Spec K(B)` of a dense open
integral scheme `jB : h_B ⟶ M₂` yields a reduced representing scheme `T`. -/
@[blueprint "finite_eq_residue_reduced"]
theorem finiteEqResidue_isReduced
    {K : Type u} [Field K]
    (M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    {S : StackOver (Spec (CommRingCat.of K))}
    (D : IntegralClosedSubstack S)
    (q : StackOver.Hom S (StackOver.ofAlgSpace M₂))
    (Q : letI : D.W.objects.IsClosedUnderMapObj := D.W.isClosedUnderMapObj
      SpaceRep (Pseudofunctor.StrongTrans.vcomp D.W.objects.ι q.left)
        (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)))
    (T : Scheme.{u}) (eT : yoneda.obj T ≅ Q.space) :
    AlgebraicGeometry.IsReduced T := by
  classical
  let _ : D.W.objects.IsClosedUnderMapObj := D.W.isClosedUnderMapObj
  let pD : StackInGroupoids.Hom D.W.toStack (StackOver.ofAlgSpace M₂).X :=
    Pseudofunctor.StrongTrans.vcomp D.W.objects.ι q.left
  have hAlgEq : ∀ {b : Scheme.{u}ᵒᵖ}
      {x y : (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor.obj ⟨b⟩},
      (x ≅ y) → x.down.as = y.down.as := fun iso => Discrete.eq_of_hom iso.hom
  -- Step 1: Take a reduced surjective étale atlas `p_U : h_{U_D} ⟶ D.W`.
  obtain ⟨U_D, p_U, hp_et, hp_surj⟩ := D.etaleAtlas_exists
  have : AlgebraicGeometry.IsReduced U_D := D.etaleAtlases_reduced U_D p_U hp_et hp_surj
  -- Step 2: Pull back `p_U` along the universal object `T ⟶ D.W`.
  let sT : D.W.toStack.toSchPseudofunctor.obj ⟨op T⟩ := (Q.objOf (eT.hom.app (op T) (𝟙 T))).fst
  let tT : (schemeStack T).toSchPseudofunctor.StrongTrans D.W.toStack.toSchPseudofunctor :=
    (StackInGroupoids.yonedaEquiv T D.W.toStack).inverse.obj sT
  obtain ⟨R_et, hR_et⟩ := hp_et.2.2 T tT
  obtain ⟨R_surj, hR_surj⟩ := hp_surj.2.2 T tT
  obtain ⟨π, hπ_et⟩ := (holdsViaSome_iff_exists R_et.toBase).mp hR_et
  -- Step 3: Show `R_et.space ≅ R_surj.space` over `T`, so `fWT : π.U ⟶ T` is also surjective.
  obtain ⟨α, hα⟩ := spaceRep_space_iso R_et R_surj
  have hR_et_surj : HoldsViaSome @Surjective R_et.toBase := by
    obtain ⟨πs, hπs⟩ := (holdsViaSome_iff_exists R_surj.toBase).mp hR_surj
    have hα_etale : EtaleAtlas (πs.a ≫ α.inv) :=
      { etale := presheaf_comp_iso πs.a α.symm πs.isEtaleAtlas.etale
        surjective := presheaf_comp_iso πs.a α.symm πs.isEtaleAtlas.surjective }
    refine (holdsViaSome_iff_exists R_et.toBase).mpr ⟨⟨πs.U, πs.a ≫ α.inv, hα_etale⟩, ?_⟩
    have heq : (πs.a ≫ α.inv) ≫ R_et.toBase = πs.a ≫ R_surj.toBase := by
      rw [Category.assoc, ← hα, Iso.inv_hom_id_assoc]
    rwa [heq]
  have hR_et_every := (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl))
    R_et.isAlgebraicSpace R_et.toBase).mp hR_et_surj
  have hπ_surj : Surjective (yoneda.preimage (π.a ≫ R_et.toBase)) := hR_et_every π
  let fWT : π.U ⟶ T := yoneda.preimage (π.a ≫ R_et.toBase)
  have : Etale fWT := hπ_et
  have : Surjective fWT := hπ_surj
  -- Step 4: By flat-surjective descent, it suffices to prove `IsReduced π.U`.
  suffices AlgebraicGeometry.IsReduced π.U by
    exact Stacks.AlgebraicGeometry.isReduced_of_flat_of_surjective fWT
  -- Step 5: Pull back the open immersion `jB : h_B ⟶ M₂` along `U_D ⟶ D.W ⟶ M₂`.
  let qU_st : (schemeStack U_D).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.vcomp p_U pD
  let qU : yoneda.obj U_D ⟶ M₂.left.obj :=
    { app := fun b => TypeCat.ofHom fun u =>
        ((qU_st.app ⟨b⟩).toFunctor.obj (schemePt u)).down.as
      naturality := fun {b b'} w => by
        ext u
        let niso := (Cat.Hom.toNatIso (qU_st.naturality w.toLoc)).app (schemePt u)
        exact (congrArg (fun z => ((qU_st.app ⟨b'⟩).toFunctor.obj z).down.as)
          (schemePt_map w u).symm).trans (hAlgEq niso) }
  obtain ⟨U_B, j_UB, f_B_pre, hpb_UB⟩ := hjB_open.1 qU
  have hopen_UB : IsOpenImmersion j_UB := hjB_open.2 qU f_B_pre j_UB hpb_UB
  have : IsOpenImmersion j_UB := hopen_UB
  have : AlgebraicGeometry.IsReduced U_B := Stacks.AlgebraicGeometry.isReduced_of_etale j_UB
  let f_B : U_B ⟶ B := yoneda.preimage f_B_pre
  let W_fib : Scheme.{u} := f_B.fiber (genericPoint B)
  have : AlgebraicGeometry.IsReduced W_fib :=
    Stacks.AlgebraicGeometry.isReduced_fiber_genericPoint f_B
  -- Step 6: Show `R_et.space ≅ yoneda.obj W_fib`, hence `π.U ⟶ W_fib` is étale.
  obtain ⟨β⟩ := spaceRep_fiber_iso M₂ (B.fromSpecResidueField (genericPoint B)) jB pD Q T eT
    U_D p_U R_et qU (fun _ => rfl) U_B j_UB f_B_pre hpb_UB
  let g : π.U ⟶ W_fib := yoneda.preimage (π.a ≫ β.hom)
  have hg_pb : IsPullback (𝟙 (yoneda.obj π.U)) (yoneda.map g) π.a β.inv := by
    have hsq : CommSq (𝟙 (yoneda.obj π.U)) (yoneda.map g) π.a β.inv :=
      ⟨by
        change 𝟙 (yoneda.obj π.U) ≫ π.a = yoneda.map (yoneda.preimage (π.a ≫ β.hom)) ≫ β.inv
        rw [Category.id_comp, yoneda.map_preimage, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]⟩
    exact @IsPullback.of_horiz_isIso _ _ _ _ _ _ _ _ _ _
      (IsIso.id _) (Iso.isIso_inv β) hsq
  have hg_etale : Etale g :=
    π.isEtaleAtlas.etale.2 β.inv (𝟙 (yoneda.obj π.U)) g hg_pb
  have : Etale g := hg_etale
  exact Stacks.AlgebraicGeometry.isReduced_of_etale g

end HodgeAtoms.Stack
