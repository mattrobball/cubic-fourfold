module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Spaces.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.KernelPairRelation
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_quotient.stacks_02WW_general
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_coequalizer
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.site_inclusion_fppf

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- A scheme morphism over `S` between objects of the big fppf site of `S` lifts to a morphism
of that site. -/
private theorem exists_map_toScheme_eq {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS}
    (f : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj Y)
    (hf : f ≫ B.inclusion.map Y.hom = B.inclusion.map X.hom) :
    ∃ g : X ⟶ Y, (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g = f := by
  refine ⟨Over.homMk (ObjectProperty.homMk f) ?_, rfl⟩
  apply B.inclusion.map_injective
  rw [Functor.map_comp]
  exact hf

/-- A commutative square of presheaves of sets which is a pullback at every object is a
pullback. -/
private theorem isPullback_of_app_proof {C : Type*} [Category.{u} C]
    {P X₂ X₃ X₄ : Cᵒᵖ ⥤ Type u}
    {t : P ⟶ X₂} {l : P ⟶ X₃} {r : X₂ ⟶ X₄} {b : X₃ ⟶ X₄} (w : t ≫ r = l ≫ b)
    (h : ∀ T, IsPullback (t.app T) (l.app T) (r.app T) (b.app T)) : IsPullback t l r b := by
  refine IsPullback.of_isLimit' ⟨w⟩ ?_
  apply evaluationJointlyReflectsLimits
  intro T
  refine IsLimit.equivOfNatIsoOfIso ?_ _ _ ?_ (h T).isLimit
  · exact cospanIsoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · refine Cone.ext (Iso.refl _) ?_
    rintro (_ | _ | _)
    all_goals cat_disch

/-- (a) The library atlas of `G` on `B`, its kernel pair `R_B`, and the resulting étale
equivalence relation on the underlying schemes (Stacks 0262 parts (1)-(2), transported from
schemes over `S` along `Over.forget`). -/
private theorem exists_atlasData (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (G : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS G) :
    ∃ (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (f : yoneda.obj U ⟶ G) (R : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (s t : R ⟶ U),
      IsPullback (yoneda.map s) (yoneda.map t) f f ∧
      MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) f ∧
      MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) f ∧
      Spaces.EtaleEquivRel ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t)
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s) := by
  obtain ⟨U_B, f, hsurj, hetale⟩ := hG.exists_atlas
  have hr : yoneda.relativelyRepresentable f :=
    Functor.relativelyRepresentable.diag_iff.1 hG.diagonal_representable f
  set R_B := hr.pullback f with hRdef
  set s_B := hr.fst' f with hsdef
  set t_B := hr.snd f with htdef
  have hR : IsPullback (yoneda.map s_B) (yoneda.map t_B) f f := hr.isPullback' f
  -- The relation over `S`, from Stacks 0262 part (1).
  have hOver : IsEquivalenceRelation ((Over.post B.inclusion).map s_B)
      ((Over.post B.inclusion).map t_B) :=
    Stacks.AlgebraicGeometry.Space.isEquivalenceRelation_of_isPullback B S hS f s_B t_B hR
  obtain ⟨e_over⟩ := hOver.nonempty_equivalenceRelation
  -- Joint monicity on schemes: `(s, t) : R ⟶ U ×_S U` is a monomorphism.
  have hstr1 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B ≫ B.inclusion.map U_B.hom =
      B.inclusion.map R_B.hom := by
    have hmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B = B.inclusion.map s_B.left := rfl
    rw [hmap, ← B.inclusion.map_comp, Over.w s_B]
  have hstr2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B ≫ B.inclusion.map U_B.hom =
      B.inclusion.map R_B.hom := by
    have hmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B = B.inclusion.map t_B.left := rfl
    rw [hmap, ← B.inclusion.map_comp, Over.w t_B]
  haveI hjm : JointlyMono₂ ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B) := by
    constructor
    intro T x y h1 h2
    let T' : Over S := Over.mk (x ≫ B.inclusion.map R_B.hom)
    let x_over : T' ⟶ (Over.post B.inclusion).obj R_B := Over.homMk x rfl
    let y_over : T' ⟶ (Over.post B.inclusion).obj R_B := Over.homMk y (by
      show y ≫ B.inclusion.map R_B.hom = x ≫ B.inclusion.map R_B.hom
      rw [← hstr2, ← Category.assoc, ← Category.assoc, h2, Category.assoc, hstr2])
    have hxy : x_over = y_over := e_over.right_cancellation x_over y_over (by
      apply Over.OverMorphism.ext
      exact h1) (by
      apply Over.OverMorphism.ext
      exact h2)
    exact congrArg Over.Hom.left hxy
  haveI : JointlyMono₂ ((Over.forget S).map ((Over.post B.inclusion).map s_B))
      ((Over.forget S).map ((Over.post B.inclusion).map t_B)) := hjm
  -- Transport the equivalence relation from `Over S` to schemes.
  let e_sch : EquivalenceRelation ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B)
      ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B) :=
    { __ := e_over.toReflexiveRelation.map (Over.forget S)
      __ := e_over.toSymmetricRelation.map (Over.forget S)
      __ := e_over.toTransitiveRelation.map (Over.forget S) }
  have het_t : Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B) :=
    hetale.property f (yoneda.map s_B) t_B hR
  have het_s : Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B) :=
    hetale.property f (yoneda.map t_B) s_B hR.flip
  exact ⟨U_B, f, R_B, s_B, t_B, hR, hsurj, hetale,
    ⟨e_sch.isEquivalenceRelation, het_t, het_s⟩⟩

/-- (b) The quotient of an étale equivalence relation on schemes is a TauCeti algebraic space
with an étale presentation, and a map `s, t`-coequalizing structure map to `S` descends to
`qS : F ⟶ h_S`. -/
private theorem exists_quotientSpace {S U R : Scheme.{u}} (s t : R ⟶ U) (uS : U ⟶ S)
    (hRel : Spaces.EtaleEquivRel s t) (hst : s ≫ uS = t ≫ uS) :
    ∃ (F : SchemePresheaf.{u}) (_ : Spaces.IsAlgebraicSpace F)
      (qS : F ⟶ yoneda.obj S) (a : yoneda.obj U ⟶ F),
      Spaces.EtaleAtlas a ∧ a ≫ qS = yoneda.map uS ∧
      IsPullback (yoneda.map t) (yoneda.map s) a a := by
  obtain ⟨Q, qAlg, hAtlas, hpb⟩ := etaleEquivRel_quotientGeneral s t hRel
  have hφ : Spaces.AlgSpace.ofScheme.map t ≫ Spaces.AlgSpace.ofScheme.map uS =
      Spaces.AlgSpace.ofScheme.map s ≫ Spaces.AlgSpace.ofScheme.map uS := by
    simp [← Functor.map_comp, hst]
  obtain ⟨fAlg, hfAlg, -⟩ := etaleEquivRel_coequalizer s t Q qAlg hAtlas hpb
    (Spaces.AlgSpace.ofScheme.obj S) (Spaces.AlgSpace.ofScheme.map uS) hφ
  refine ⟨Q.obj, Q.property, fAlg.hom, qAlg.hom, hAtlas, ?_, hpb⟩
  have h := congrArg (fun φ : Spaces.AlgSpace.ofScheme.obj U ⟶
    Spaces.AlgSpace.ofScheme.obj S => φ.hom) hfAlg
  exact h

/-- (c) The atlas of `F` restricts to an atlas of the restriction to `B`, with the same kernel
pair (on `B`) and surjective étale base changes. -/
private theorem exists_restrictedAtlas (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    {U_B R_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {s_B t_B : R_B ⟶ U_B}
    {F : SchemePresheaf.{u}} {qS : F ⟶ yoneda.obj S}
    {a : yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U_B) ⟶ F}
    (haq : a ≫ qS = yoneda.map (B.inclusion.map U_B.hom))
    (ha : Spaces.EtaleAtlas a)
    (hpb : IsPullback (yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B))
      (yoneda.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B)) a a) :
    ∃ aB : yoneda.obj U_B ⟶ (spaceRestriction B S hS F qS).toFunctor,
      IsPullback (yoneda.map s_B) (yoneda.map t_B) aB aB ∧
      MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) aB ∧
      MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) aB := by
  -- The restricted atlas, from the atlas point over `U_B`.
  set u0 : F.obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U_B)) := yonedaEquiv a with hu0def
  have hu0 : u0 ∈ (spaceRestriction B S hS F qS).obj (op U_B) := by
    rw [mem_spaceRestriction_iff]
    have h := congrArg yonedaEquiv haq
    simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map, hu0def] using h
  set aB : yoneda.obj U_B ⟶ (spaceRestriction B S hS F qS).toFunctor :=
    yonedaEquiv.symm ⟨u0, hu0⟩ with haBdef
  have haB_app : ∀ (X : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (v : X ⟶ U_B),
      (aB.app (op X) v).1 = a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X))
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v) := by
    intro X v
    have e1 : aB.app (op X) v =
        (spaceRestriction B S hS F qS).toFunctor.map v.op
          (⟨u0, hu0⟩ : (spaceRestriction B S hS F qS).toFunctor.obj (op U_B)) := by
      rw [haBdef]
      rfl
    rw [e1]
    show F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v).op u0 =
      a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X)) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v)
    have e2 := a.naturality_apply ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v).op
      (𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U_B))
    have e3 : u0 = a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U_B))
        (𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U_B)) := rfl
    rw [e3]
    exact e2.symm
  -- Its kernel pair on `B` is `R_B`, from the kernel pair of `a` on all schemes.
  have hw_ab : a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj R_B))
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B) =
      a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj R_B))
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B) := by
    have h := congrArg yonedaEquiv hpb.w
    simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] using h
  have hRaB : IsPullback (yoneda.map s_B) (yoneda.map t_B) aB aB := by
    have hw_w : yoneda.map s_B ≫ aB = yoneda.map t_B ≫ aB := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      apply Subtype.ext
      rw [haB_app, haB_app]
      exact hw_ab
    refine isPullback_of_app_proof hw_w (fun X => ?_)
    have hY := hpb.map ((evaluation _ _).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop)))
    rw [Types.isPullback_iff]
    refine ⟨congrArg (fun φ => φ.app X) hw_w, ?_, ?_⟩
    · rintro h h' ⟨e1, e2⟩
      change h ≫ s_B = h' ≫ s_B at e1
      change h ≫ t_B = h' ≫ t_B at e2
      apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
      refine Types.ext_of_isPullback hY (x₁ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)
        (y₁ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h') ?_ ?_
      · change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h' ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ e1
      · change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h' ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg _ e2
    · intro v1 v2 e
      have heq : a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1) =
          a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X.unop))
            ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2) := by
        have hval := congrArg Subtype.val e
        rwa [haB_app, haB_app] at hval
      obtain ⟨l_sch, hl1, hl2⟩ := Types.exists_of_isPullback hY
        ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2) heq
      change l_sch ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1 at hl1
      change l_sch ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B =
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2 at hl2
      have hs1 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B ≫ B.inclusion.map U_B.hom =
          B.inclusion.map R_B.hom := by
        have hmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B = B.inclusion.map s_B.left := rfl
        rw [hmap, ← B.inclusion.map_comp, Over.w s_B]
      have hv1 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1 ≫ B.inclusion.map U_B.hom =
          B.inclusion.map X.unop.hom := by
        have hmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1 = B.inclusion.map v1.left := rfl
        rw [hmap, ← B.inclusion.map_comp, Over.w v1]
      obtain ⟨l_B, hl_B⟩ := exists_map_toScheme_eq l_sch (by
        rw [← hs1, ← Category.assoc, hl1, hv1])
      refine ⟨l_B, ?_, ?_⟩
      · apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
        show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (l_B ≫ s_B) =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1
        rw [Functor.map_comp, hl_B]
        exact hl1
      · apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
        show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (l_B ≫ t_B) =
          (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2
        rw [Functor.map_comp, hl_B]
        exact hl2
  -- Every base change of `aB` along an object of `B` is represented by a scheme of `B`
  -- whose second projection is the corresponding base change of `a`, hence étale surjective.
  have hexists : ∀ (X : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (g : yoneda.obj X ⟶ (spaceRestriction B S hS F qS).toFunctor),
      ∃ (W : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (fstB : W ⟶ U_B) (sndB : W ⟶ X),
        IsPullback (yoneda.map fstB) (yoneda.map sndB) aB g ∧
        Etale ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map sndB) ∧
        Surjective ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map sndB) := by
    intro X g
    have hg_app : ∀ (Y : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (v : Y ⟶ X),
        (g.app (op Y) v).1 = F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v).op
          (yonedaEquiv g).1 := by
      intro Y v
      have e := g.naturality_apply v.op (𝟙 X)
      change g.app (op Y) v =
        (spaceRestriction B S hS F qS).toFunctor.map v.op (g.app (op X) (𝟙 X)) at e
      rw [e]
      rfl
    have hxmem : qS.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X)) (yonedaEquiv g).1 =
        B.inclusion.map X.hom :=
      (mem_spaceRestriction_iff B S hS F qS (op X) (yonedaEquiv g).1).1 (yonedaEquiv g).2
    set gall : yoneda.obj ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X) ⟶ F :=
      yonedaEquiv.symm (yonedaEquiv g).1 with hgalldef
    set hr := ha.relativelyRepresentable with hrdef
    set W_sch := hr.pullback gall with hWdef
    set fst_sch := hr.fst' gall with hfstdef
    set snd_sch := hr.snd gall with hsnddef
    have hpbW : IsPullback (yoneda.map fst_sch) (yoneda.map snd_sch) a gall :=
      hr.isPullback' gall
    have hgallq : gall ≫ qS = yoneda.map (B.inclusion.map X.hom) := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map, hgalldef, Equiv.apply_symm_apply]
      exact hxmem
    have hkey : fst_sch ≫ B.inclusion.map U_B.hom =
        snd_sch ≫ B.inclusion.map X.hom := by
      have h1 : yoneda.map fst_sch ≫ (a ≫ qS) = yoneda.map snd_sch ≫ (gall ≫ qS) := by
        rw [← Category.assoc, ← Category.assoc, hpbW.w]
      rw [haq, hgallq, ← yoneda.map_comp, ← yoneda.map_comp] at h1
      exact yoneda.map_injective h1
    have hmono : Mono (pullback.lift snd_sch fst_sch hkey.symm) := by
      constructor
      intro Z k k' hk
      have e1 : k ≫ fst_sch = k' ≫ fst_sch := by
        have h := congrArg (fun m => m ≫ pullback.snd (B.inclusion.map X.hom)
          (B.inclusion.map U_B.hom)) hk
        simpa using h
      have e2 : k ≫ snd_sch = k' ≫ snd_sch := by
        have h := congrArg (fun m => m ≫ pullback.fst (B.inclusion.map X.hom)
          (B.inclusion.map U_B.hom)) hk
        simpa using h
      refine Types.ext_of_isPullback (hpbW.map ((evaluation _ _).obj (op Z)))
        (x₁ := k) (y₁ := k') ?_ ?_
      · simpa using e1
      · simpa using e2
    haveI := hmono
    have hW : B.Contains W_sch := Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B
      (pullback.lift snd_sch fst_sch hkey.symm)
      (Stacks.AlgebraicGeometry.Scheme.size_pullback_lt (B.inclusion.map X.hom) (B.inclusion.map U_B.hom)
        X.left.property U_B.left.property)
    set W_B := Stacks.AlgebraicGeometry.siteObject B S hS hW (snd_sch ≫ B.inclusion.map X.hom) with hWBdef
    obtain ⟨fstB, hfstB⟩ := exists_map_toScheme_eq (X := W_B) (Y := U_B) fst_sch
      (show fst_sch ≫ B.inclusion.map U_B.hom = B.inclusion.map W_B.hom from hkey)
    obtain ⟨sndB, hsndB⟩ := exists_map_toScheme_eq (X := W_B) (Y := X) snd_sch
      (show snd_sch ≫ B.inclusion.map X.hom = B.inclusion.map W_B.hom from rfl)
    have hgall1 : gall.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X))
        (𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X)) = (yonedaEquiv g).1 := by
      show F.map (𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X)).op (yonedaEquiv g).1 = _
      simp
    have hwpt : a.app (op W_sch) fst_sch = F.map snd_sch.op (yonedaEquiv g).1 := by
      have h := congrArg yonedaEquiv hpbW.w
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] at h
      rw [h]
      have e := gall.naturality_apply snd_sch.op
        (𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X))
      change gall.app (op W_sch) snd_sch =
        F.map snd_sch.op (gall.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X))
          (𝟙 ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X))) at e
      rw [hgall1] at e
      exact e
    have hw_eq : yoneda.map fstB ≫ aB = yoneda.map sndB ≫ g := by
      apply yonedaEquiv.injective
      simp only [yonedaEquiv_comp, yonedaEquiv_yoneda_map]
      apply Subtype.ext
      rw [haB_app, hfstB, hg_app, hsndB]
      exact hwpt
    refine ⟨W_B, fstB, sndB, ?_, ?_, ?_⟩
    · refine isPullback_of_app_proof hw_eq (fun X' => ?_)
      have hY := hpbW.map ((evaluation _ _).obj (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X'.unop)))
      rw [Types.isPullback_iff]
      refine ⟨congrArg (fun φ => φ.app X') hw_eq, ?_, ?_⟩
      · rintro h h' ⟨e1, e2⟩
        change h ≫ fstB = h' ≫ fstB at e1
        change h ≫ sndB = h' ≫ sndB at e2
        apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
        refine Types.ext_of_isPullback hY (x₁ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h)
          (y₁ := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h') ?_ ?_
        · change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h ≫ fst_sch =
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h' ≫ fst_sch
          rw [← hfstB, ← Functor.map_comp, ← Functor.map_comp]
          exact congrArg _ e1
        · change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h ≫ snd_sch =
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map h' ≫ snd_sch
          rw [← hsndB, ← Functor.map_comp, ← Functor.map_comp]
          exact congrArg _ e2
      · intro v1 v2 e
        have heqF : a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X'.unop))
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1) =
            F.map ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2).op (yonedaEquiv g).1 := by
          have hval := congrArg Subtype.val e
          rwa [haB_app, hg_app] at hval
        have heq : a.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X'.unop))
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1) =
            gall.app (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X'.unop))
              ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2) := heqF
        obtain ⟨l_sch, hl1, hl2⟩ := Types.exists_of_isPullback hY
          ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2) heq
        change l_sch ≫ fst_sch = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1 at hl1
        change l_sch ≫ snd_sch = (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2 at hl2
        have hl_over : l_sch ≫ B.inclusion.map W_B.hom =
            B.inclusion.map X'.unop.hom := by
          show l_sch ≫ (snd_sch ≫ B.inclusion.map X.hom) = _
          rw [← Category.assoc, hl2]
          have hmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2 = B.inclusion.map v2.left := rfl
          rw [hmap, ← B.inclusion.map_comp, Over.w v2]
        obtain ⟨l_B, hl_B⟩ := exists_map_toScheme_eq (X := X'.unop) (Y := W_B)
          (l_sch : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj X'.unop ⟶
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj W_B) hl_over
        refine ⟨l_B, ?_, ?_⟩
        · apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
          show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (l_B ≫ fstB) =
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v1
          rw [Functor.map_comp, hl_B, hfstB]
          exact hl1
        · apply (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective
          show (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map (l_B ≫ sndB) =
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map v2
          rw [Functor.map_comp, hl_B, hsndB]
          exact hl2
    · rw [hsndB]
      exact ha.etale_snd gall
    · rw [hsndB]
      exact ha.surjective_snd gall
  refine ⟨aB, hRaB, ?_, ?_⟩
  · haveI : MorphismProperty.RespectsIso (@Surjective.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    haveI : MorphismProperty.RespectsIso (MorphismProperty.inverseImage
        (@Surjective.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) :=
      MorphismProperty.RespectsIso.inverseImage _ _
    refine MorphismProperty.relative.of_exists (fun {X} g => ?_)
    obtain ⟨W, fstB, sndB, hpb_, -, hsurj_snd⟩ := hexists X g
    exact ⟨W, yoneda.map fstB, sndB, hpb_, hsurj_snd⟩
  · haveI : MorphismProperty.RespectsIso (@Etale.{u} : MorphismProperty Scheme.{u}) :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    haveI : MorphismProperty.RespectsIso (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u})
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) :=
      MorphismProperty.RespectsIso.inverseImage _ _
    refine MorphismProperty.relative.of_exists (fun {X} g => ?_)
    obtain ⟨W, fstB, sndB, hpb_, het_snd, -⟩ := hexists X g
    exact ⟨W, yoneda.map fstB, sndB, hpb_, het_snd⟩

/-- The restriction of an fppf sheaf on all schemes is a sheaf on the big fppf site of `S`
(continuity of the site inclusion). -/
private theorem isSheaf_spaceRestriction_proof (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {F : SchemePresheaf.{u}} (qS : F ⟶ yoneda.obj S)
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F) :
    Presheaf.IsSheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)
      (spaceRestriction B S hS F qS).toFunctor := by
  have hcont : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).IsContinuous (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS)
      Scheme.fppfTopology.{u} := bigFppfOver_toScheme_isContinuous_fppf B S hS
  have hF' := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op_comp_isSheaf_of_isSheaf
    (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) Scheme.fppfTopology.{u} F hF
  have hY := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).op_comp_isSheaf_of_isSheaf
    (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) Scheme.fppfTopology.{u} (yoneda.obj S)
    (Scheme.fppfTopology.{u}.yoneda.obj S).property
  rw [isSheaf_iff_isSheaf_of_type] at hF' hY ⊢
  rw [Subfunctor.isSheaf_iff _ hF']
  intro X s hs
  rw [mem_spaceRestriction_iff]
  refine (hY _ hs).isSeparatedFor.ext (fun Y f hf => ?_)
  have h1 := (mem_spaceRestriction_iff B S hS F qS (op Y) _).1 hf
  have h2 := NatTrans.naturality_apply qS ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f).op s
  have h3 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f ≫ qS.app _ s = B.inclusion.map Y.hom :=
    h2.symm.trans h1
  change (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f ≫ qS.app _ s =
    (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map f ≫ B.inclusion.map X.unop.hom
  rw [h3, ← Over.w f]
  rfl

/-- (d)+(e) Both `G` and the restriction are the coequalizer on `B` of the same kernel pair of
the atlas from `U_B`, hence they are isomorphic. -/
private theorem nonempty_iso_spaceRestriction (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    {U_B R_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS} {s_B t_B : R_B ⟶ U_B}
    {G : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS G)
    {f : yoneda.obj U_B ⟶ G} (hR : IsPullback (yoneda.map s_B) (yoneda.map t_B) f f)
    (hsurj_f : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) f)
    (hetale_f : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) f)
    {F : SchemePresheaf.{u}} {qS : F ⟶ yoneda.obj S}
    (hF : Presheaf.IsSheaf Scheme.fppfTopology F)
    {aB : yoneda.obj U_B ⟶ (spaceRestriction B S hS F qS).toFunctor}
    (hRaB : IsPullback (yoneda.map s_B) (yoneda.map t_B) aB aB)
    (hsurj_aB : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) aB)
    (hetale_aB : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)) aB)
    (hRalg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS
      (spaceRestriction B S hS F qS).toFunctor) :
    Nonempty ((spaceRestriction B S hS F qS).toFunctor ≅ G) := by
  obtain ⟨hRsh, hUsh, hcGne⟩ := Stacks.AlgebraicGeometry.Space.isCoequalizer_of_surjectiveEtale B S hS f s_B t_B hR hG
    hsurj_f hetale_f
  obtain ⟨hcG⟩ := hcGne
  obtain ⟨hRsh2, hUsh2, hcRne⟩ := Stacks.AlgebraicGeometry.Space.isCoequalizer_of_surjectiveEtale B S hS aB s_B t_B hRaB
    hRalg hsurj_aB hetale_aB
  obtain ⟨hcR⟩ := hcRne
  exact ⟨(sheafToPresheaf (Stacks.AlgebraicGeometry.BigFppfOver.topology B S hS) (Type u)).mapIso
    (IsColimit.coconePointUniqueUpToIso hcR hcG)⟩

/-- Reverse space bridge, objects: every `StacksFrontier` algebraic space over `S` on the big fppf
site `B` is, up to isomorphism, the restriction to `B` of a TauCeti algebraic space over `S` on
all schemes that has an étale presentation by a scheme of `B` (Stacks 03Y6 / 04X2 read in the
other direction: the quotient of the étale equivalence relation of a chart of `B`). -/
@[blueprint "def.stack_layer.stacks_bridge.space_restriction_ess_surj"]
theorem exists_spaceRestriction_iso (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (G : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS G) :
    ∃ (F : SchemePresheaf.{u}) (_ : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace F)
      (q : F ⟶ yoneda.obj S) (π : EtalePresentation F),
      B.Contains π.U ∧ Nonempty ((spaceRestriction B S hS F q).toFunctor ≅ G) := by
  obtain ⟨U_B, f, R_B, s_B, t_B, hR, hsurj, hetale, hRel⟩ :=
    exists_atlasData B S hS G hG
  have hst : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B ≫ B.inclusion.map U_B.hom =
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B ≫ B.inclusion.map U_B.hom := by
    have e1 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B ≫ B.inclusion.map U_B.hom =
        B.inclusion.map R_B.hom := by
      have hmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B = B.inclusion.map t_B.left := rfl
      rw [hmap, ← B.inclusion.map_comp, Over.w t_B]
    have e2 : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B ≫ B.inclusion.map U_B.hom =
        B.inclusion.map R_B.hom := by
      have hmap : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B = B.inclusion.map s_B.left := rfl
      rw [hmap, ← B.inclusion.map_comp, Over.w s_B]
    rw [e1, e2]
  obtain ⟨F, hF, qS, a, ha_atlas, haq, hpb⟩ := exists_quotientSpace
    ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B) ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B)
    (B.inclusion.map U_B.hom) hRel hst
  let π : EtalePresentation F := ⟨(Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj U_B, a, ha_atlas⟩
  obtain ⟨aB, hRaB, hsurj_aB, hetale_aB⟩ :=
    exists_restrictedAtlas B S hS haq ha_atlas hpb
  have hπ : B.Contains π.U := U_B.left.property
  have hRalg : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS
      (spaceRestriction B S hS F qS).toFunctor :=
    isAlgebraicSpace_spaceRestriction B S hS F hF qS π hπ
  have hnc : Nonempty ((spaceRestriction B S hS F qS).toFunctor ≅ G) :=
    nonempty_iso_spaceRestriction B S hS hG hR hsurj hetale hF.isSheaf hRaB hsurj_aB
      hetale_aB hRalg
  exact ⟨F, hF, qS, π, hπ, hnc⟩

end HodgeAtoms.Stack.StacksBridge
