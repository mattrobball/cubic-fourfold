module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.Pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The restricted relation scheme: the open subscheme of `R0` where both `s` and `t` factor
through the saturated open immersion `o`, with restricted projections `s', t' : R ⟶ U`, still
finite, flat and locally of finite presentation, and with the universal property of the
fibre product along `(s, t)` and `(o, o)`. -/
@[blueprint "finite_inertia_slice_restricted_scheme_pullback"]
theorem finiteInertia_sliceRestrictedSchemePullback (W0 : StackInGroupoids.{u})
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (R0rep : SpaceRep a0 a0) (R0 : Scheme.{u})
    (ε : yoneda.obj R0 ≅ R0rep.space) (s t : R0 ⟶ U0)
    (hs : ε.hom ≫ R0rep.toSource = yoneda.map s)
    (ht : ε.hom ≫ R0rep.toBase = yoneda.map t)
    (hsfin : IsFinite s) (htfin : IsFinite t)
    (hsflat : Flat s) (htflat : Flat t)
    (hslfp : LocallyOfFinitePresentation s) (htlfp : LocallyOfFinitePresentation t)
    (U : Scheme.{u}) (o : U ⟶ U0) (ho : AlgebraicGeometry.IsOpenImmersion o)
    (hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ U0),
      Nonempty ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ U, w ≫ o = u₁) ↔ ∃ w : T ⟶ U, w ≫ o = u₂)) :
    ∃ (R : Scheme.{u}) (ρ : R ⟶ R0) (s' t' : R ⟶ U),
      ρ ≫ s = s' ≫ o ∧ ρ ≫ t = t' ≫ o ∧
      IsFinite s' ∧ IsFinite t' ∧
      Flat s' ∧ Flat t' ∧
      LocallyOfFinitePresentation s' ∧ LocallyOfFinitePresentation t' ∧
      (∀ (T : Scheme.{u}) (r : T ⟶ R0) (u₁ u₂ : T ⟶ U),
        r ≫ s = u₁ ≫ o → r ≫ t = u₂ ≫ o →
        ∃! w : T ⟶ R, w ≫ ρ = r ∧ w ≫ s' = u₁ ∧ w ≫ t' = u₂) := by
  classical
  haveI : AlgebraicGeometry.IsOpenImmersion o := ho
  haveI : Mono o := AlgebraicGeometry.IsOpenImmersion.mono o
  haveI : IsFinite s := hsfin
  haveI : IsFinite t := htfin
  haveI : Flat s := hsflat
  haveI : Flat t := htflat
  haveI : LocallyOfFinitePresentation s := hslfp
  haveI : LocallyOfFinitePresentation t := htlfp
  -- A point of `R0` is an isomorphism in `W0` between its source and target points,
  -- by the representation `R0rep`.
  have hIsoOf : ∀ (T : Scheme.{u}) (r : T ⟶ R0),
      Nonempty ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (r ≫ s))).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (r ≫ t))).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) := by
    intro T r
    let x : R0rep.space.obj (op T) := ε.hom.app (op T) r
    let c := R0rep.objOf x
    have hsrc : R0rep.toSource.app (op T) x = r ≫ s := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op T)) r
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h
    have htgt : R0rep.toBase.app (op T) x = r ≫ t := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app ht (op T)) r
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h
    have hfsteq : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U0) (op T) c.fst =
        r ≫ s := (R0rep.toSource_app (op T) x).trans hsrc
    have hsndeq : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U0) (op T) c.snd =
        r ≫ t := (R0rep.toBase_app (op T) x).trans htgt
    have hfst : c.fst = ULift.up (Discrete.mk (r ≫ s)) :=
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U0) (op T)).symm_apply_eq.mpr
        hfsteq.symm).symm
    have hsnd : c.snd = ULift.up (Discrete.mk (r ≫ t)) :=
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U0) (op T)).symm_apply_eq.mpr
        hsndeq.symm).symm
    have hciso := c.iso
    rw [hfst, hsnd] at hciso
    exact ⟨hciso⟩
  have hfactor : ∀ (T : Scheme.{u}) (r : T ⟶ R0),
      (∃ w : T ⟶ U, w ≫ o = r ≫ s) ↔ ∃ w : T ⟶ U, w ≫ o = r ≫ t :=
    fun T r => hsat T (r ≫ s) (r ≫ t) (hIsoOf T r)
  -- The restricted target projection on the `s`-pullback, from saturation.
  obtain ⟨t', ht'⟩ := (hfactor (Limits.pullback s o) (Limits.pullback.fst s o)).mp
    ⟨Limits.pullback.snd s o, Limits.pullback.condition.symm⟩
  -- Symmetrically, the restricted source projection on the `t`-pullback.
  obtain ⟨s'', hs''⟩ := (hfactor (Limits.pullback t o) (Limits.pullback.fst t o)).mpr
    ⟨Limits.pullback.snd t o, Limits.pullback.condition.symm⟩
  -- The two one-sided pullbacks are isomorphic: saturation identifies them.
  let φ : Limits.pullback s o ⟶ Limits.pullback t o :=
    Limits.pullback.lift (Limits.pullback.fst s o) t' ht'.symm
  let ψ : Limits.pullback t o ⟶ Limits.pullback s o :=
    Limits.pullback.lift (Limits.pullback.fst t o) s'' hs''.symm
  have hφfst : φ ≫ Limits.pullback.fst t o = Limits.pullback.fst s o :=
    Limits.pullback.lift_fst _ _ _
  have hφsnd : φ ≫ Limits.pullback.snd t o = t' := Limits.pullback.lift_snd _ _ _
  have hψfst : ψ ≫ Limits.pullback.fst s o = Limits.pullback.fst t o :=
    Limits.pullback.lift_fst _ _ _
  have hψsnd : ψ ≫ Limits.pullback.snd s o = s'' := Limits.pullback.lift_snd _ _ _
  have hφs'' : φ ≫ s'' = Limits.pullback.snd s o := by
    apply (cancel_mono o).mp
    calc (φ ≫ s'') ≫ o = φ ≫ (s'' ≫ o) := Category.assoc _ _ _
      _ = φ ≫ (Limits.pullback.fst t o ≫ s) := by rw [hs'']
      _ = (φ ≫ Limits.pullback.fst t o) ≫ s := (Category.assoc _ _ _).symm
      _ = Limits.pullback.fst s o ≫ s := by rw [hφfst]
      _ = Limits.pullback.snd s o ≫ o := Limits.pullback.condition
  have hψt' : ψ ≫ t' = Limits.pullback.snd t o := by
    apply (cancel_mono o).mp
    calc (ψ ≫ t') ≫ o = ψ ≫ (t' ≫ o) := Category.assoc _ _ _
      _ = ψ ≫ (Limits.pullback.fst s o ≫ t) := by rw [ht']
      _ = (ψ ≫ Limits.pullback.fst s o) ≫ t := (Category.assoc _ _ _).symm
      _ = Limits.pullback.fst t o ≫ t := by rw [hψfst]
      _ = Limits.pullback.snd t o ≫ o := Limits.pullback.condition
  have hφψ : φ ≫ ψ = 𝟙 (Limits.pullback s o) := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, hψfst, hφfst, Category.id_comp]
    · rw [Category.assoc, hψsnd, hφs'', Category.id_comp]
  have hψφ : ψ ≫ φ = 𝟙 (Limits.pullback t o) := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, hφfst, hψfst, Category.id_comp]
    · rw [Category.assoc, hφsnd, hψt', Category.id_comp]
  let eφ : Limits.pullback s o ≅ Limits.pullback t o := ⟨φ, ψ, hφψ, hψφ⟩
  have hsq_t : CategoryTheory.IsPullback (Limits.pullback.fst s o) t' t o :=
    CategoryTheory.IsPullback.of_iso_pullback ⟨ht'.symm⟩ eφ hφfst hφsnd
  have hsq_s : CategoryTheory.IsPullback (Limits.pullback.fst s o)
      (Limits.pullback.snd s o) s o :=
    CategoryTheory.IsPullback.of_isLimit' ⟨Limits.pullback.condition⟩
      (Limits.pullbackIsPullback s o)
  have hsfin' : IsFinite (Limits.pullback.snd s o) :=
    CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq_s hsfin
  have htfin' : IsFinite t' :=
    CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq_t htfin
  have hsflat' : Flat (Limits.pullback.snd s o) :=
    CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback
      hsq_s hsflat
  have htflat' : Flat t' :=
    CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq_t htflat
  have hslfp' : LocallyOfFinitePresentation (Limits.pullback.snd s o) :=
    CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback
      hsq_s hslfp
  have htl' : LocallyOfFinitePresentation t' :=
    CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback hsq_t htlfp
  refine ⟨Limits.pullback s o, Limits.pullback.fst s o, Limits.pullback.snd s o, t',
    Limits.pullback.condition, ht'.symm, hsfin', htfin', hsflat', htflat', hslfp', htl', ?_⟩
  intro T r u₁ u₂ hr₁ hr₂
  let w : T ⟶ Limits.pullback s o := Limits.pullback.lift r u₁ hr₁
  have hwfst : w ≫ Limits.pullback.fst s o = r := Limits.pullback.lift_fst _ _ _
  have hwsnd : w ≫ Limits.pullback.snd s o = u₁ := Limits.pullback.lift_snd _ _ _
  have hwt : w ≫ t' = u₂ := by
    apply (cancel_mono o).mp
    calc (w ≫ t') ≫ o = w ≫ (t' ≫ o) := Category.assoc _ _ _
      _ = w ≫ (Limits.pullback.fst s o ≫ t) := by rw [ht']
      _ = (w ≫ Limits.pullback.fst s o) ≫ t := (Category.assoc _ _ _).symm
      _ = r ≫ t := by rw [hwfst]
      _ = u₂ ≫ o := hr₂
  refine ⟨w, ⟨hwfst, hwsnd, hwt⟩, ?_⟩
  intro y hy
  apply Limits.pullback.hom_ext
  · rw [hy.1, hwfst]
  · rw [hy.2.1, hwsnd]

end HodgeAtoms.Stack
