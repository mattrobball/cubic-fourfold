module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
import StacksFrontier.AlgebraicGeometry.Quot.ContractionUniquenessLocal
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import Hironaka.Scheme.ProjectiveBundle.Proper
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack

/-!
# Reconstruction in valuative uniqueness for stable marked maps

Given two stable marked maps over `Spec R`, an isomorphism of their restrictions to
`Spec K`, and an isomorphism of their underlying source curves over `Spec R` inducing
the underlying generic curve map, the curve isomorphism preserves the markings and
commutes with the maps to `Y`: both facts are checked after restriction to `Spec K`,
where they hold because the generic isomorphism is a marked-map isomorphism, and
`Spec K ⟶ Spec R` (resp. its first-projection base change along the flat source
curve) is scheme-theoretically dominant. This gives the marked-map isomorphism over
`Spec R` extending the generic one. It does not assert that a generic curve
isomorphism extends over `Spec R`.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

noncomputable section

/-- Reconstruction of a marked-map isomorphism over `Spec R` from a generic
isomorphism and an isomorphism of the underlying source curves over `Spec R`
inducing the generic curve map. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.reconstruction"]
theorem stableMap_valuative_uniqueness_reconstruction {S Y : Scheme.{u}} (sY : Y ⟶ S) (n : ℕ)
    [AlgebraicGeometry.IsIntegral Y] [Smooth sY] [IsGrothendieckProjective sY]
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
    (sR : Spec (CommRingCat.of R) ⟶ S)
    (ξ ξ' : ObjectProperty.FullSubcategory
      (fun ξ : MarkedMapObject sY sR n =>
        TauCeti.AlgebraicGeometry.PrestableMap.IsStableMap ξ.of.obj))
    (j : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) ⟶ Over.mk sR)
    (hjleft : j.left = Spec.map (CommRingCat.ofHom (algebraMap R K)))
    (ι : (markedMapPull sY n j).obj ξ.obj ≅ (markedMapPull sY n j).obj ξ'.obj)
    (e : ξ.obj.of.obj.curve.total ≅ ξ'.obj.of.obj.curve.total)
    (he_over : e.hom ≫ ξ'.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase)
    (he_pull : pullback.map ξ.obj.of.obj.curve.toBase j.left ξ'.obj.of.obj.curve.toBase j.left
        e.hom (𝟙 _) (𝟙 _) (by simp [he_over]) (by simp) =
      ι.hom.iso.hom.hom.curve.hom) :
    ∃ φ : ξ ≅ ξ', (markedMapPull sY n j).mapIso ((ObjectProperty.ι _).mapIso φ) = ι := by
  have hkdom : IsSchemeTheoreticallyDominant j.left := by
    rw [hjleft]
    exact (isSchemeTheoreticallyDominant_SpecMap_iff _).mpr (IsFractionRing.injective R K)
  have hkqc : QuasiCompact j.left := by
    rw [hjleft]
    exact inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap R K))))
  haveI := hkdom
  haveI := hkqc
  -- The map of a pulled-back marked map, projected to `Y`, is the first projection
  -- followed by the original map and the projection to `Y`.
  have hmapY : ∀ X : MarkedMapObject sY sR n,
      ((markedMapPull sY n j).obj X).of.obj.map ≫
          pullback.fst sY (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)).hom =
        pullback.fst X.of.obj.curve.toBase j.left ≫ X.of.obj.map ≫ pullback.fst sY sR :=
    fun X => MarkedMapPrestack.pull_map_fst j X
  -- The marking of a pulled-back marked map lies over `j.left` followed by the marking.
  have hmarkfst : ∀ (X : MarkedMapObject sY sR n) (i : Fin n),
      ((markedMapPull sY n j).obj X).of.obj.curve.marking i ≫
          pullback.fst X.of.obj.curve.toBase j.left =
        j.left ≫ X.of.obj.curve.marking i := by
    intro X i
    exact X.of.obj.curve.pullback_marking_fst j.left i
  have hH := ι.hom.iso.hom.hom.hom_comp_map
  -- Compatibility with `Y`, after projection to `Y`: precomposing with the
  -- scheme-theoretically dominant first projection `C ×_R Spec K ⟶ C` reduces to the
  -- `hom_comp_map` equation of `ι` projected to `Y`, which is `hmapY` on both sides.
  have hY : (e.hom ≫ ξ'.obj.of.obj.map) ≫ pullback.fst sY sR =
      ξ.obj.of.obj.map ≫ pullback.fst sY sR := by
    haveI : IsProper sY := IsGrothendieckProjective.isProper sY
    haveI : IsSeparated sY := inferInstance
    refine Stacks.AlgebraicGeometry.eq_of_comp_eq_of_isSchemeTheoreticallyDominant sY ?_
      (pullback.fst ξ.obj.of.obj.curve.toBase j.left) ?_
    · have hw'a : ξ'.obj.of.obj.map ≫ pullback.snd sY sR ≫ sR =
          ξ'.obj.of.obj.curve.toBase ≫ sR := by
        rw [← Category.assoc, ξ'.obj.of.obj.w]
      have hwa : ξ.obj.of.obj.map ≫ pullback.snd sY sR ≫ sR =
          ξ.obj.of.obj.curve.toBase ≫ sR := by
        rw [← Category.assoc, ξ.obj.of.obj.w]
      have he_overa : e.hom ≫ ξ'.obj.of.obj.curve.toBase ≫ sR =
          ξ.obj.of.obj.curve.toBase ≫ sR := by
        rw [← Category.assoc, he_over]
      simp only [Category.assoc, pullback.condition, hw'a, hwa, he_overa]
    · have h2 := congrArg (· ≫ pullback.fst sY
        (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)).hom) hH
      rw [Category.assoc, hmapY ξ'.obj, hmapY ξ.obj, ← he_pull] at h2
      erw [Stacks.CategoryTheory.Limits.pullback.map_fst_assoc] at h2
      rw [Category.assoc]
      exact h2
  -- Hence `e.hom` commutes with the maps to `Y ×_S Spec R`: the `Y`-component is `hY`
  -- and the `Spec R`-component is the structure morphism on both sides.
  have hYfull : e.hom ≫ ξ'.obj.of.obj.map = ξ.obj.of.obj.map := by
    refine pullback.hom_ext ?_ ?_
    · simpa only [Category.assoc] using hY
    · simp only [Category.assoc, ξ'.obj.of.obj.w, ξ.obj.of.obj.w, he_over]
  -- Compatibility with the markings: precomposing with `Spec K ⟶ Spec R` reduces to the
  -- marking equation of `ι`, composed with the first projection of the target curve.
  have hmark : ∀ i : Fin n,
      ξ.obj.of.obj.curve.marking i ≫ e.hom = ξ'.obj.of.obj.curve.marking i := by
    intro i
    refine Stacks.AlgebraicGeometry.eq_of_comp_eq_of_isSchemeTheoreticallyDominant ξ'.obj.of.obj.curve.toBase ?_
      j.left ?_
    · simp [he_over]
    · have h2 := congrArg (· ≫ pullback.fst ξ'.obj.of.obj.curve.toBase j.left)
        (ι.hom.iso.hom.hom.curve.marking_comp_hom i)
      erw [Category.assoc] at h2
      rw [← he_pull] at h2
      erw [Stacks.CategoryTheory.Limits.pullback.map_fst] at h2
      erw [← Category.assoc] at h2
      erw [hmarkfst ξ.obj i, hmarkfst ξ'.obj i] at h2
      simpa only [Category.assoc] using h2
  -- The curve isomorphism, preserving markings and commuting with the maps to the
  -- target, is a prestable-map isomorphism, hence a marked-map isomorphism.
  refine ⟨ObjectProperty.isoMk _ (Core.isoMk (ObjectProperty.isoMk _
    (PrestableMap.isoMk (PointedPrestableFamily.isoMk e he_over hmark)
      (by rw [PointedPrestableFamily.isoMk_hom_hom]; exact hYfull)))), ?_⟩
  -- The restriction formula for `markedMapPull` on curves, as in `uniqueness.lean`.
  have hm : ∀ {X X' : MarkedMapObject sY sR n} (θ : X ⟶ X'),
      (((markedMapPull sY n j).map θ).iso.hom.hom.curve.hom) =
        pullback.map X.of.obj.curve.toBase j.left X'.of.obj.curve.toBase j.left
          θ.iso.hom.hom.curve.hom (𝟙 _) (𝟙 _) (by simp) (by simp) :=
    fun θ => MarkedMapPrestack.pull_map_curve j θ
  apply Iso.ext
  apply Core.hom_ext
  apply ObjectProperty.hom_ext
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  simp only [Functor.mapIso_hom]
  rw [hm]
  simp only [ObjectProperty.ι_map, ObjectProperty.isoMk_hom,
    ObjectProperty.homMk_hom, Core.isoMk_hom_iso, PrestableMap.isoMk_hom_curve,
    PointedPrestableFamily.isoMk_hom_hom]
  exact he_pull

end

end HodgeAtoms.Stack
