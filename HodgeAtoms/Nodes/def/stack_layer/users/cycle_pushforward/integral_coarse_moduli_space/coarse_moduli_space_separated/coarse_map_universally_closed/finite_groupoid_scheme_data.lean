module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FiniteFlat
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.OverPullbackLeft

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The presentation `R0 ⇒ U0` of `W0` by the representing scheme of the self fibre product
`h_U0 ×_{a0, W0, a0} h_U0` is a groupoid scheme (in the StacksFrontier sense): there are a base
scheme `S`, a groupoid scheme `G` over `S` with source and target finite locally free, and
isomorphisms of its object scheme with `U0` and its arrow scheme with `R0` taking source and
target to `s` and `t`, and `R0` represents isomorphisms: for every scheme `T` and maps
`u₁ u₂ : T ⟶ U0` whose images in `W0` are isomorphic, there is a map `T ⟶ R0` over `s` and `t`
(Stacks Project, Tag 0DUE, middle part of the proof, via Groupoids Lemma 39.24.1, Tag 03JE). -/
@[blueprint "finite_groupoid_scheme_data"]
theorem finiteGroupoid_scheme_data (W0 : StackInGroupoids.{u})
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (R0rep : SpaceRep a0 a0) (R0 : Scheme.{u})
    (ε : yoneda.obj R0 ≅ R0rep.space) (s t : R0 ⟶ U0)
    (hs : ε.hom ≫ R0rep.toSource = yoneda.map s)
    (ht : ε.hom ≫ R0rep.toBase = yoneda.map t)
    (hsfin : IsFinite s) (htfin : IsFinite t)
    (hsflat : Flat s) (htflat : Flat t)
    (hslfp : LocallyOfFinitePresentation s) (htlfp : LocallyOfFinitePresentation t) :
    ∃ (S : Scheme.{u}) (G : Stacks.Groupoids.GroupoidScheme S)
      (eU : G.objects.left ≅ U0) (eR : G.arrows.left ≅ R0),
      Stacks.Morphisms.IsFiniteLocallyFree G.source.left ∧
      Stacks.Morphisms.IsFiniteLocallyFree G.target.left ∧
      eR.hom ≫ s = G.source.left ≫ eU.hom ∧
      eR.hom ≫ t = G.target.left ≫ eU.hom ∧
      ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ U0),
        Nonempty
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp a0).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp a0).app
              ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
        ∃ w : T ⟶ R0, w ≫ s = u₁ ∧ w ≫ t = u₂ := by
  classical
  obtain ⟨G, hsource, htarget, -, -⟩ :=
    wellNighAffine_groupoid_laws W0 U0 a0 R0rep R0 ε s t hs ht
  have htoSource_pointOf : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoryTheory.Limits.CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor),
      R0rep.toSource.app b (R0rep.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv b c.fst := by
    intro b c
    rw [R0rep.toSource_app]
    obtain ⟨e⟩ := R0rep.pointOf_eq_iff.mp (R0rep.pointOf_objOf (R0rep.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U0) e.hom.fst
  have htoBase_pointOf : ∀ {b : Scheme.{u}ᵒᵖ}
      (c : CategoryTheory.Limits.CategoricalPullback (a0.app ⟨b⟩).toFunctor (a0.app ⟨b⟩).toFunctor),
      R0rep.toBase.app b (R0rep.pointOf c) =
        Pseudofunctor.ofPresheaf.objEquiv b c.snd := by
    intro b c
    rw [R0rep.toBase_app]
    obtain ⟨e⟩ := R0rep.pointOf_eq_iff.mp (R0rep.pointOf_objOf (R0rep.pointOf c))
    exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj U0) e.hom.snd
  let srcO : Over.mk (CategoryTheory.Limits.terminal.from R0) ⟶
      Over.mk (CategoryTheory.Limits.terminal.from U0) :=
    Over.homMk G.source (CategoryTheory.Limits.terminal.hom_ext _ _)
  let tgtO : Over.mk (CategoryTheory.Limits.terminal.from R0) ⟶
      Over.mk (CategoryTheory.Limits.terminal.from U0) :=
    Over.homMk G.target (CategoryTheory.Limits.terminal.hom_ext _ _)
  have hsrcO : srcO.left = G.source := rfl
  have htgtO : tgtO.left = G.target := rfl
  let swapL : CategoryTheory.Limits.pullback G.source G.target ⟶
      CategoryTheory.Limits.pullback G.target G.source :=
    CategoryTheory.Limits.pullback.lift
      (CategoryTheory.Limits.pullback.snd G.source G.target)
      (CategoryTheory.Limits.pullback.fst G.source G.target)
      (CategoryTheory.Limits.pullback.condition).symm
  have hswapfst : swapL ≫ CategoryTheory.Limits.pullback.fst G.target G.source =
      CategoryTheory.Limits.pullback.snd G.source G.target :=
    CategoryTheory.Limits.pullback.lift_fst _ _ _
  have hswapsnd : swapL ≫ CategoryTheory.Limits.pullback.snd G.target G.source =
      CategoryTheory.Limits.pullback.fst G.source G.target :=
    CategoryTheory.Limits.pullback.lift_snd _ _ _
  have key : ∀ {T : Over (CategoryTheory.Limits.terminal Scheme.{u})}
      (a b : T ⟶ Over.mk (CategoryTheory.Limits.terminal.from R0))
      (w : a ≫ srcO = b ≫ tgtO),
      (CategoryTheory.Limits.pullback.lift a b w).left ≫
          ((Stacks.AlgebraicGeometry.overPullbackLeftIso srcO tgtO).hom ≫ swapL ≫ G.composition) =
        CategoryTheory.Limits.pullback.lift b.left a.left (by
          have hw := congrArg CategoryTheory.Over.Hom.left w
          simp only [CategoryTheory.Over.comp_left, hsrcO, htgtO] at hw
          exact hw.symm) ≫ G.composition := by
    intro T a b w
    have hw : b.left ≫ G.target = a.left ≫ G.source := by
      have h := congrArg CategoryTheory.Over.Hom.left w
      simp only [CategoryTheory.Over.comp_left, hsrcO, htgtO] at h
      exact h.symm
    have hfst : (CategoryTheory.Limits.pullback.lift a b w).left ≫
        (CategoryTheory.Limits.pullback.fst srcO tgtO).left = a.left := by
      have h := congrArg CategoryTheory.Over.Hom.left
        (CategoryTheory.Limits.pullback.lift_fst a b w)
      simpa only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left] using h
    have hsnd : (CategoryTheory.Limits.pullback.lift a b w).left ≫
        (CategoryTheory.Limits.pullback.snd srcO tgtO).left = b.left := by
      have h := congrArg CategoryTheory.Over.Hom.left
        (CategoryTheory.Limits.pullback.lift_snd a b w)
      simpa only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left] using h
    have hlift : (CategoryTheory.Limits.pullback.lift a b w).left ≫ (Stacks.AlgebraicGeometry.overPullbackLeftIso srcO tgtO).hom =
        CategoryTheory.Limits.pullback.lift a.left b.left hw.symm := by
      apply CategoryTheory.Limits.pullback.hom_ext
      · rw [Category.assoc, Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_fst, hfst]
        exact (CategoryTheory.Limits.pullback.lift_fst _ _ _).symm
      · rw [Category.assoc, Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_snd, hsnd]
        exact (CategoryTheory.Limits.pullback.lift_snd _ _ _).symm
    rw [← Category.assoc, hlift, ← Category.assoc]
    congr 1
    apply CategoryTheory.Limits.pullback.hom_ext
    · rw [Category.assoc, hswapfst, CategoryTheory.Limits.pullback.lift_snd,
        CategoryTheory.Limits.pullback.lift_fst]
    · rw [Category.assoc, hswapsnd, CategoryTheory.Limits.pullback.lift_fst,
        CategoryTheory.Limits.pullback.lift_snd]
  let GS : Stacks.Groupoids.GroupoidScheme (CategoryTheory.Limits.terminal Scheme.{u}) :=
    { objects := Over.mk (CategoryTheory.Limits.terminal.from U0)
      arrows := Over.mk (CategoryTheory.Limits.terminal.from R0)
      source := srcO
      target := tgtO
      comp := Over.homMk ((Stacks.AlgebraicGeometry.overPullbackLeftIso srcO tgtO).hom ≫ swapL ≫ G.composition)
        (CategoryTheory.Limits.terminal.hom_ext _ _)
      identity := Over.homMk G.unit (CategoryTheory.Limits.terminal.hom_ext _ _)
      inverse := Over.homMk G.inverse (CategoryTheory.Limits.terminal.hom_ext _ _)
      source_identity := Over.OverMorphism.ext G.unit_source
      target_identity := Over.OverMorphism.ext G.unit_target
      source_inverse := Over.OverMorphism.ext G.inverse_source
      target_inverse := Over.OverMorphism.ext G.inverse_target
      source_comp := Over.OverMorphism.ext (by
        have hsnd := Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_snd srcO tgtO
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left, hsrcO, htgtO]
        rw [← hsnd]
        simp only [Category.assoc, G.composition_source, hsrcO, htgtO]
        congr 1
        rw [← Category.assoc, hswapfst]
        rfl)
      target_comp := Over.OverMorphism.ext (by
        have hfst := Stacks.AlgebraicGeometry.overPullbackLeftIso_hom_fst srcO tgtO
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left, hsrcO, htgtO]
        rw [← hfst]
        simp only [Category.assoc, G.composition_target, hsrcO, htgtO]
        congr 1
        rw [← Category.assoc, hswapsnd]
        rfl)
      left_identity := by
        intro T f w
        apply Over.OverMorphism.ext
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left]
        rw [key (f ≫ tgtO ≫ Over.homMk G.unit (CategoryTheory.Limits.terminal.hom_ext _ _)) f w]
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left, htgtO]
        exact G.right_unit f.left
      right_identity := by
        intro T f w
        apply Over.OverMorphism.ext
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left]
        rw [key f (f ≫ srcO ≫ Over.homMk G.unit (CategoryTheory.Limits.terminal.hom_ext _ _)) w]
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left, hsrcO]
        exact G.left_unit f.left
      left_inverse := by
        intro T f w
        apply Over.OverMorphism.ext
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left]
        rw [key (f ≫ Over.homMk G.inverse (CategoryTheory.Limits.terminal.hom_ext _ _)) f w]
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left]
        exact G.left_inverse f.left
      right_inverse := by
        intro T f w
        apply Over.OverMorphism.ext
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left]
        rw [key f (f ≫ Over.homMk G.inverse (CategoryTheory.Limits.terminal.hom_ext _ _)) w]
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left]
        exact G.right_inverse f.left
      assoc := by
        intro T f g h wfg wgh w₁ w₂
        have wfg' : f.left ≫ G.source = g.left ≫ G.target := by
          have hh := congrArg CategoryTheory.Over.Hom.left wfg
          simpa only [CategoryTheory.Over.comp_left, hsrcO, htgtO] using hh
        have wgh' : g.left ≫ G.source = h.left ≫ G.target := by
          have hh := congrArg CategoryTheory.Over.Hom.left wgh
          simpa only [CategoryTheory.Over.comp_left, hsrcO, htgtO] using hh
        apply Over.OverMorphism.ext
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left]
        rw [key (CategoryTheory.Limits.pullback.lift f g wfg ≫
            Over.homMk ((Stacks.AlgebraicGeometry.overPullbackLeftIso srcO tgtO).hom ≫ swapL ≫ G.composition)
              (CategoryTheory.Limits.terminal.hom_ext _ _)) h w₁,
          key f (CategoryTheory.Limits.pullback.lift g h wgh ≫
            Over.homMk ((Stacks.AlgebraicGeometry.overPullbackLeftIso srcO tgtO).hom ≫ swapL ≫ G.composition)
              (CategoryTheory.Limits.terminal.hom_ext _ _)) w₂]
        simp only [CategoryTheory.Over.comp_left, CategoryTheory.Over.homMk_left]
        simp only [key f g wfg, key g h wgh]
        exact (G.associativity h.left g.left f.left wgh'.symm wfg'.symm).symm }
  refine ⟨CategoryTheory.Limits.terminal Scheme.{u}, GS, Iso.refl _, Iso.refl _, ?_, ?_, ?_, ?_, ?_⟩
  · have h : GS.source.left = s := hsource
    rw [h]
    exact (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
      s).mpr ⟨hsfin, hsflat, hslfp⟩
  · have h : GS.target.left = t := htarget
    rw [h]
    exact (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
      t).mpr ⟨htfin, htflat, htlfp⟩
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact hsource.symm
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact htarget.symm
  · intro T u₁ u₂ hα
    obtain ⟨α⟩ := hα
    let c : CategoryTheory.Limits.CategoricalPullback (a0.app ⟨op T⟩).toFunctor (a0.app ⟨op T⟩).toFunctor :=
      ⟨ULift.up (Discrete.mk u₁), ULift.up (Discrete.mk u₂), α⟩
    let w : T ⟶ R0 := ε.inv.app (op T) (R0rep.pointOf c)
    have hpt : ε.hom.app (op T) (ε.inv.app (op T) (R0rep.pointOf c)) =
        R0rep.pointOf c := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app ε.inv_hom_id (op T))
        (R0rep.pointOf c)
      simpa using h
    refine ⟨w, ?_, ?_⟩
    · have happ : (yoneda.map s).app (op T) w = u₁ := by
        show (yoneda.map s).app (op T) (ε.inv.app (op T) (R0rep.pointOf c)) = u₁
        rw [← hs]
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, hpt, htoSource_pointOf]
        rfl
      exact happ
    · have happ : (yoneda.map t).app (op T) w = u₂ := by
        show (yoneda.map t).app (op T) (ε.inv.app (op T) (R0rep.pointOf c)) = u₂
        rw [← ht]
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, hpt, htoBase_pointOf]
        rfl
      exact happ

end HodgeAtoms.Stack
