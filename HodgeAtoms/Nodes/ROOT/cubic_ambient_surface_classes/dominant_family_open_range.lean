module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family_contains

import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.surface_family_contains.api
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.application_base_locally_noetherian
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import TauCeti.Topology.Constructible.Basic
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.AlgebraicGeometry.RationalPoint.Image

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

/-- The parameter image of a dominant family of surfaces contains a nonempty Zariski open set. -/
@[blueprint "cubic_family_open_range"]
theorem exists_isOpen_subset_range_toB (F : CubicSurfaceFamily)
    (hF : Dense (Set.range F.toB)) :
    ∃ V : Set («def.parameter_space_of_cubics».2.1.toScheme),
      IsOpen V ∧ V.Nonempty ∧ V ⊆ Set.range F.toB := by
  classical
  let P := «def.parameter_space_of_cubics»
  let B := P.2.1.toScheme
  let base : B ⟶ Spec (CommRingCat.of ℂ) := P.2.1.ι ≫ P.1.hom
  have : IsIntegral F.T := F.isIntegral_T
  have : Smooth (F.toB ≫ base) := F.smooth_T
  have : QuasiCompact (F.toB ≫ base) := F.quasiCompact_T
  have : LocallyOfFiniteType F.toB := locallyOfFiniteType_of_comp F.toB base
  have : IsLocallyNoetherian P.1.left :=
    «def.parameter_space_of_cubics.smooth_fiber_locus.flat.application_base_locally_noetherian»
  have : IsLocallyNoetherian B := isLocallyNoetherian_of_isOpenImmersion P.2.1.ι
  have : IsLocallyNoetherian F.T := LocallyOfFiniteType.isLocallyNoetherian (F.toB ≫ base)
  have : CompactSpace F.T := QuasiCompact.compactSpace_of_compactSpace (F.toB ≫ base)
  have : IsNoetherian F.T := ⟨⟩
  have hcon : IsLocallyConstructible (Set.range F.toB) := by
    rw [← Set.image_univ]
    exact F.toB.isLocallyConstructible_image IsConstructible.univ.isLocallyConstructible
  let x : B := F.toB (genericPoint F.T)
  let g := B.affineCover.f (B.affineCover.idx x)
  have hdense : Dense (g ⁻¹' Set.range F.toB) :=
    dense_iff_inter_open.mpr fun S hS hSne => by
      obtain ⟨_, ⟨y, hy, rfl⟩, hy'⟩ :=
        hF.inter_open_nonempty _ (g.isOpenEmbedding.isOpenMap S hS) (hSne.image g)
      exact ⟨y, hy, hy'⟩
  have hc := (hcon.preimage_of_isOpenEmbedding g.isOpenEmbedding).isConstructible
  have hne : (interior (g ⁻¹' Set.range F.toB)).Nonempty := by
    have : Nonempty ↥(B.affineCover.X (B.affineCover.idx x)) := by
      obtain ⟨y, -⟩ := B.affineCover.covers x
      exact ⟨y⟩
    exact (hc.dense_interior hdense).nonempty
  exact ⟨g '' interior (g ⁻¹' Set.range F.toB),
    g.isOpenEmbedding.isOpenMap _ isOpen_interior, hne.image _,
    Set.image_subset_iff.mpr interior_subset⟩

/-- Over a complex point in the parameter image of a family of surfaces, the family has a member. -/
theorem CubicSurfaceFamily.exists_contains_of_underlying_mem_range (F : CubicSurfaceFamily)
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom)))
    (hb : Point.underlying b ∈ Set.range F.toB) :
    ∃ D : pointsOfDimension (pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2,
      F.Contains b D := by
  classical
  let P := «def.parameter_space_of_cubics»
  let B := P.2.1.toScheme
  let base : B ⟶ Spec (CommRingCat.of ℂ) := P.2.1.ι ≫ P.1.hom
  have : IsIntegral F.T := F.isIntegral_T
  have : Smooth (F.toB ≫ base) := F.smooth_T
  have : LocallyOfFiniteType F.toB := locallyOfFiniteType_of_comp F.toB base
  obtain ⟨t, ht⟩ := (F.toB.exists_comp_eq_iff_mem_range b.left).2 hb
  have htbase : t ≫ F.toB ≫ base = 𝟙 _ := by
    rw [← Category.assoc, ht]
    exact Over.w b
  obtain ⟨hint, hdim⟩ := F.fiber_integral t htbase
  let p := P.2.2.2
  let π := pullback.fst F.toB p
  let Wt := pullback (F.i ≫ π) t
  let Xt := pullback π t
  let Xb := pullback p b.left
  have : IsIntegral Wt := hint
  have : IsClosedImmersion F.i := F.isClosedImmersion_i
  let j₀ : Wt ⟶ Xt :=
    (pullbackRightPullbackFstIso π t F.i).inv ≫ pullback.snd F.i (pullback.fst π t)
  have hXt : IsPullback (pullback.fst π t ≫ pullback.snd F.toB p) (pullback.snd π t)
      p b.left := by
    rw [← ht]
    exact (IsPullback.of_hasPullback π t).paste_horiz (IsPullback.of_hasPullback F.toB p).flip
  let e : Xt ≅ Xb := hXt.isoPullback
  let j : Wt ⟶ Xb := j₀ ≫ e.hom
  have hj : j ≫ pullback.fst p b.left =
      pullback.fst (F.i ≫ π) t ≫ F.i ≫ pullback.snd F.toB p := by
    simp [j, j₀, e, Category.assoc]
  have : IsClosedImmersion j := by
    dsimp [j, j₀]
    infer_instance
  have hbclosed : IsClosedImmersion b.left :=
    isClosedImmersion_of_comp_eq_id base b.left (Over.w b)
  let η : Wt := genericPoint Wt
  have hη : Order.height η = 2 := by
    have h := TauCeti.height_eq_topologicalKrullDim_closure_singleton η
    rw [genericPoint_closure, (Homeomorph.Set.univ ↥Wt).isHomeomorph.topologicalKrullDim_eq,
      hdim] at h
    exact WithBot.coe_injective h
  let D : pointsOfDimension Xb 2 :=
    ⟨j η, (mem_pointsOfDimension).2 ⟨2, (j.height_apply_eq_height η).trans hη, rfl⟩⟩
  refine ⟨D, F.contains_of_fiber t ht ?_⟩
  rw [← hj, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    Set.preimage_image_eq _ (pullback.fst p b.left).isClosedEmbedding.injective]
  rw [← Set.image_univ, ← genericPoint_closure Wt,
    ← j.isClosedEmbedding.closure_image_eq, Set.image_singleton]

end HodgeAtoms
