module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.AffineQuotientPoints
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.OverPullbackLeft
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
import StacksFrontier.AlgebraicGeometry.Groupoids.FiniteFlatAffine.BaseChangeGlobalSections
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_data
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_affines
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Transport an affine scheme groupoid to a groupoid scheme over the terminal base, with
source, target, identity, inverse and composition those of the affine scheme groupoid
(composition via the over-category pullback identification, the pullback swap and the
groupoid composition), identifying its invariant spectrum with the spectrum of the
equalizer subring of the source and target maps. -/
theorem groupoidSchemeOfAffineSchemeGroupoid (V R : Scheme.{u}) [IsAffine V] [IsAffine R]
    (G : AffineSchemeGroupoid V R)
    (hsFin : IsFinite G.source) (hsFlat : Flat G.source)
    (hsLfp : LocallyOfFinitePresentation G.source)
    (htFin : IsFinite G.target) (htFlat : Flat G.target)
    (htLfp : LocallyOfFinitePresentation G.target) :
    ∃ GS : Stacks.Groupoids.GroupoidScheme (CategoryTheory.Limits.terminal Scheme.{u}),
      ∃ ho : GS.objects.left = V, ∃ ha : GS.arrows.left = R,
      ∃ hs : GS.source.left ≫ eqToHom ho = eqToHom ha ≫ G.source,
      ∃ ht : GS.target.left ≫ eqToHom ho = eqToHom ha ≫ G.target,
        (eqToHom ho ≫ G.unit = GS.identity.left ≫ eqToHom ha) ∧
        (GS.inverse.left ≫ eqToHom ha = eqToHom ha ≫ G.inverse) ∧
        (GS.comp.left ≫ eqToHom ha =
          (Stacks.AlgebraicGeometry.overPullbackLeftIso GS.source GS.target).hom ≫
            CategoryTheory.Limits.pullback.lift
              (CategoryTheory.Limits.pullback.snd GS.source.left GS.target.left ≫ eqToHom ha)
              (CategoryTheory.Limits.pullback.fst GS.source.left GS.target.left ≫ eqToHom ha)
              (by
                have hcond := congrArg (· ≫ eqToHom ho)
                  (CategoryTheory.Limits.pullback.condition
                    (f := GS.source.left) (g := GS.target.left))
                simp only [Category.assoc] at hcond
                simp only [Category.assoc, ← hs, ← ht]
                exact hcond.symm) ≫ G.composition) ∧
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (u₀ u₁ : Spec (CommRingCat.of K) ⟶ V),
        u₀ ≫ (V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
            (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))) =
          u₁ ≫ (V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
            (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))) →
        ∃ r : Spec (CommRingCat.of K) ⟶ R, r ≫ G.target = u₀ ∧ r ≫ G.source = u₁ := by
  let srcO : Over.mk (CategoryTheory.Limits.terminal.from R) ⟶
      Over.mk (CategoryTheory.Limits.terminal.from V) :=
    Over.homMk G.source (CategoryTheory.Limits.terminal.hom_ext _ _)
  let tgtO : Over.mk (CategoryTheory.Limits.terminal.from R) ⟶
      Over.mk (CategoryTheory.Limits.terminal.from V) :=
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
      (a b : T ⟶ Over.mk (CategoryTheory.Limits.terminal.from R))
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
    { objects := Over.mk (CategoryTheory.Limits.terminal.from V)
      arrows := Over.mk (CategoryTheory.Limits.terminal.from R)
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
  have hGSsrc : GS.source.left = G.source := rfl
  have hGStgt : GS.target.left = G.target := rfl
  have hGSid : GS.identity.left = G.unit := rfl
  have hGSinv : GS.inverse.left = G.inverse := rfl
  have hGScomp : GS.comp.left =
      (Stacks.AlgebraicGeometry.overPullbackLeftIso srcO tgtO).hom ≫ swapL ≫ G.composition := rfl
  refine ⟨GS, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [eqToHom_refl, Category.comp_id, Category.id_comp, hGSsrc]
  · simp only [eqToHom_refl, Category.comp_id, Category.id_comp, hGStgt]
  · simp only [eqToHom_refl, Category.comp_id, Category.id_comp, hGSid]
  · simp only [eqToHom_refl, Category.comp_id, Category.id_comp, hGSinv]
  · simp only [eqToHom_refl, Category.comp_id, hGScomp]
    rfl
  · intro K _ _ u₀ u₁ h
    haveI : IsAffine GS.objects.left := inferInstanceAs (IsAffine V)
    haveI : IsAffine GS.arrows.left := inferInstanceAs (IsAffine R)
    haveI : Stacks.Morphisms.IsFiniteLocallyFree GS.source.left :=
      (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
        G.source).mpr ⟨hsFin, hsFlat, hsLfp⟩
    haveI : Stacks.Morphisms.IsFiniteLocallyFree GS.target.left :=
      (Stacks.Morphisms.isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation
        G.target).mpr ⟨htFin, htFlat, htLfp⟩
    have hspec : Stacks.AlgebraicGeometry.GroupoidScheme.objectsToInvariantSpectrum GS =
        V.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
          (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))) := by
      have hring : Stacks.AlgebraicGeometry.invariantRing GS =
          G.source.appTop.hom.eqLocus G.target.appTop.hom := rfl
      rw [Stacks.AlgebraicGeometry.GroupoidScheme.objectsToInvariantSpectrum_eq_isoSpec_comp]
      rfl
    obtain ⟨r, hr_t, hr_s⟩ :=
      (Stacks.AlgebraicGeometry.GroupoidScheme.comp_objectsToInvariantSpectrum_eq_iff
        GS K u₀ u₁).mp (by rw [hspec]; exact h)
    exact ⟨r, hr_t, hr_s⟩

end HodgeAtoms.Stack
