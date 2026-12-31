module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.site_inclusion_fppf
public import StacksFrontier.AlgebraicGeometry.Spaces.Flat
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms
public import StacksFrontier.AlgebraicGeometry.Spaces.SmoothAtlas
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import StacksFrontier.AlgebraicGeometry.Spaces.RelationSize

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- A representable open immersion over `S` restricts to an open immersion on the big
fppf site. Each representing open subscheme lies in the site by monomorphism. -/
@[blueprint "space_restriction_open_immersion"]
theorem isOpenImmersion_spaceRestrictionMap_of_presheaf_isOpenImmersion
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F F' : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S} {q' : F' ⟶ yoneda.obj S}
    (f : F ⟶ F') (hf : f ≫ q' = q)
    (hk : (@AlgebraicGeometry.IsOpenImmersion.{u}).presheaf f) :
    Stacks.AlgebraicGeometry.Space.IsOpenImmersion B S hS (spaceRestrictionMap f hf) := by
  refine MorphismProperty.relative.of_exists (fun T g => ?_)
  obtain ⟨W, p₂, fstT, hpb⟩ := hk.rep (yonedaEquiv.symm (yonedaEquiv g).1)
  have hopen : AlgebraicGeometry.IsOpenImmersion p₂ := hk.property _ fstT p₂ hpb
  have : Mono p₂ := AlgebraicGeometry.IsOpenImmersion.mono p₂
  have hW : B.Contains W := Stacks.AlgebraicGeometry.BigFppfSite.contains_of_mono B p₂ T.left.property
  let ι := Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS
  let W' : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.siteObject B S hS hW (p₂ ≫ B.inclusion.map T.hom)
  let snd : W' ⟶ T := Over.homMk (ObjectProperty.homMk p₂)
    (B.inclusion.map_injective (by rw [Functor.map_comp]; rfl))
  have hsnd : ι.map snd = p₂ := rfl
  -- The section of `F'` over `T` lies over the structure map of `T` over `S`.
  have hgq : (yonedaEquiv.symm (yonedaEquiv g).1 :
      yoneda.obj (ι.obj T) ⟶ F') ≫ q' =
      yoneda.map (B.inclusion.map T.hom) := by
    have h1 : q'.app (op (ι.obj T)) (yonedaEquiv g).1 =
        yonedaEquiv (yoneda.map (B.inclusion.map T.hom)) := by
      rw [yonedaEquiv_yoneda_map]
      exact (mem_spaceRestriction_iff B S hS F' q' (op T) (yonedaEquiv g).1).1
        (yonedaEquiv g).2
    rw [yonedaEquiv_symm_naturality_right, h1, Equiv.symm_apply_apply]
  have hfstq : fstT ≫ q = yoneda.map (p₂ ≫ B.inclusion.map T.hom) := by
    calc fstT ≫ q = fstT ≫ f ≫ q' := by rw [hf]
      _ = yoneda.map p₂ ≫ (yonedaEquiv.symm (yonedaEquiv g).1 :
          yoneda.obj (ι.obj T) ⟶ F') ≫ q' := by
        rw [← Category.assoc, hpb.w, Category.assoc]
      _ = yoneda.map (p₂ ≫ B.inclusion.map T.hom) := by
        rw [hgq, ← yoneda.map_comp]
  -- The section of the restriction of `F` over `W'` given by `fstT`.
  let xW : (spaceRestriction B S hS F q).toFunctor.obj (op W') :=
    ⟨(yonedaEquiv fstT : F.obj (op W)),
      (mem_spaceRestriction_iff B S hS F q (op W') _).2 (by
        rw [← yonedaEquiv_comp, hfstq, yonedaEquiv_yoneda_map]
        rfl)⟩
  have hsec : (spaceRestriction B S hS F' q').toFunctor.map snd.op (yonedaEquiv g) =
      (spaceRestrictionMap f hf).app (op W') xW := by
    apply Subtype.ext
    have e1 : ((spaceRestriction B S hS F' q').toFunctor.map snd.op
        (yonedaEquiv g)).1 = F'.map p₂.op (yonedaEquiv g).1 := rfl
    rw [e1, spaceRestrictionMap_app]
    show F'.map p₂.op (yonedaEquiv g).1 = f.app _ (yonedaEquiv fstT)
    rw [← yonedaEquiv_comp, hpb.w, ← yonedaEquiv_naturality,
      Equiv.apply_symm_apply]
  have w : yoneda.map snd ≫ g =
      yonedaEquiv.symm xW ≫ spaceRestrictionMap f hf := by
    calc yoneda.map snd ≫ g
        = yoneda.map snd ≫ yonedaEquiv.symm (yonedaEquiv g) := by
          rw [Equiv.symm_apply_apply]
      _ = yonedaEquiv.symm
          ((spaceRestriction B S hS F' q').toFunctor.map snd.op (yonedaEquiv g)) :=
        yonedaEquiv_symm_naturality_left _ _ _
      _ = yonedaEquiv.symm ((spaceRestrictionMap f hf).app (op W') xW) := by
        rw [hsec]
      _ = yonedaEquiv.symm xW ≫ spaceRestrictionMap f hf :=
        (yonedaEquiv_symm_naturality_right _ _ _).symm
  refine ⟨W', yonedaEquiv.symm xW, snd, ?_, ?_⟩
  · -- The restricted square is a pullback, by the pointwise scheme pullback.
    refine IsPullback.of_isLimit' ⟨w.symm⟩ ?_
    apply evaluationJointlyReflectsLimits
    intro Y
    have hY := hpb.map ((evaluation _ _).obj (op (ι.obj Y.unop)))
    have hpbY : IsPullback ((yonedaEquiv.symm xW).app Y) ((yoneda.map snd).app Y)
        ((spaceRestrictionMap f hf).app Y) (g.app Y) := by
      rw [Types.isPullback_iff]
      refine ⟨by
        apply ConcreteCategory.hom_ext
        intro ξ
        exact congrFun (congrArg (fun φ => φ.app Y) w.symm) ξ, ?_, ?_⟩
      · rintro h h' ⟨e₁, e₂⟩
        apply ι.map_injective
        refine Types.ext_of_isPullback hY ?_ ?_
        · have e₁' : (spaceRestriction B S hS F q).toFunctor.map h.op xW =
            (spaceRestriction B S hS F q).toFunctor.map h'.op xW := e₁
          have hv := congrArg Subtype.val e₁'
          have key : ∀ k : Y.unop ⟶ W',
              fstT.app (op (ι.obj Y.unop)) (ι.map k) =
                F.map (ι.map k).op (yonedaEquiv fstT) := by
            intro k
            rw [yonedaEquiv_naturality, yonedaEquiv_comp, yonedaEquiv_yoneda_map]
          show fstT.app _ (ι.map h) = fstT.app _ (ι.map h')
          rw [key h, key h']
          exact hv
        · have e₂' : h ≫ snd = h' ≫ snd := e₂
          change ι.map h ≫ p₂ = ι.map h' ≫ p₂
          rw [← hsnd, ← ι.map_comp, ← ι.map_comp]
          exact congrArg ι.map e₂'
      · intro z t e
        have hv : f.app (op (ι.obj Y.unop)) z.1 =
            F'.map (ι.map t).op (yonedaEquiv g).1 := by
          have hv0 := congrArg Subtype.val e
          rw [spaceRestrictionMap_app] at hv0
          have hv1 : (g.app Y) t =
              (spaceRestriction B S hS F' q').toFunctor.map t.op (yonedaEquiv g) := by
            have h1 := congrArg yonedaEquiv
              (yonedaEquiv_symm_naturality_left t
                (spaceRestriction B S hS F' q').toFunctor (yonedaEquiv g))
            rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, Equiv.apply_symm_apply,
              Equiv.symm_apply_apply] at h1
            exact h1
          rw [hv1] at hv0
          exact hv0
        have e' : f.app (op (ι.obj Y.unop)) z.1 =
            ((yonedaEquiv.symm (yonedaEquiv g).1 :
              yoneda.obj (ι.obj T) ⟶ F')).app (op (ι.obj Y.unop)) (ι.map t) := by
          rw [hv]
          rfl
        obtain ⟨k, hk₁, hk₂⟩ := Types.exists_of_isPullback hY z.1 (ι.map t) e'
        have hk₂' : k ≫ p₂ = ι.map t := hk₂
        let h : Y.unop ⟶ W' := Over.homMk (ObjectProperty.homMk k)
          (B.inclusion.map_injective (by
            rw [Functor.map_comp]
            change k ≫ p₂ ≫ B.inclusion.map T.hom = _
            rw [← Category.assoc, hk₂', ← Over.w t]
            rfl))
        have hh : ι.map h = k := rfl
        refine ⟨h, ?_, ?_⟩
        · apply Subtype.ext
          show F.map (ι.map h).op (yonedaEquiv fstT) = z.1
          rw [hh, yonedaEquiv_naturality]
          rw [show yonedaEquiv (yoneda.map k ≫ fstT) =
            fstT.app (op (ι.obj Y.unop)) k from by
              rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map]]
          exact hk₁
        · apply ι.map_injective
          show ι.map (h ≫ snd) = ι.map t
          rw [ι.map_comp, hh, hsnd, hk₂']
    refine (IsLimit.equivOfNatIsoOfIso ?_ _ _ ?_) hpbY.isLimit
    · exact (cospanCompIso ((evaluation _ _).obj Y)
        (spaceRestrictionMap f hf) g).symm
    · refine Cone.ext (Iso.refl _) ?_
      intro j
      cases j with
      | none =>
        simp [cospanCompIso_inv_app_one]
        cat_disch
      | some val =>
        cases val <;>
          simp [cospanCompIso_inv_app_left, cospanCompIso_inv_app_right] <;>
          cat_disch
  · show AlgebraicGeometry.IsOpenImmersion (ι.map snd)
    rw [hsnd]
    exact hopen

/-- The restriction of a representable open immersion over `S` is flat since it is étale. -/
@[blueprint "space_restriction_open_immersion_flat"]
theorem isFlat_spaceRestrictionMap_of_presheaf_isOpenImmersion
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F F' : SchemePresheaf.{u}} {q : F ⟶ yoneda.obj S} {q' : F' ⟶ yoneda.obj S}
    (f : F ⟶ F') (hf : f ≫ q' = q)
    (hk : (@AlgebraicGeometry.IsOpenImmersion.{u}).presheaf f) :
    Stacks.AlgebraicGeometry.Space.IsFlat B S hS (spaceRestrictionMap f hf) := by
  apply Stacks.AlgebraicGeometry.Space.isFlat_of_isEtale
  apply Stacks.AlgebraicGeometry.Space.isEtale_of_isOpenImmersion
  exact isOpenImmersion_spaceRestrictionMap_of_presheaf_isOpenImmersion f hf hk

end HodgeAtoms.Stack.StacksBridge
