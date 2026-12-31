module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator.api
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator.api
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_map_ulift
public import TauCeti.AlgebraicTopology.Cohomology.Local.Orientation
public import TauCeti.AlgebraicTopology.Cohomology.Local.Linear
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Linear
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Chart
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Smooth
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDimChart
public import SymplecticGeometry.AlgebraicTopology.Cohomology.PairChangeOfCoefficients
public import TauCeti.CategoryTheory.Linear.Int

public section

noncomputable section

open CategoryTheory Module TauCeti

namespace HodgeAtoms

section Helpers

attribute [-instance] CategoryTheory.Linear.preadditiveIntLinear

/-- The singular homology map of the pair isomorphism `φ.complZeroPairIso` is the local
homology map of `φ` at the origin. -/
theorem singularHomologyMap_complZeroPairIso_eq
    {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (φ : V ≃L[ℝ] W) (k : ℕ) :
    TopPair.singularHomologyMap (R := BU) φ.complZeroPairIso.hom k =
      TauCeti.localHomologyMap BU (⟨⇑φ, φ.continuous⟩ : C(V, W)) (S := {0})
        (T := {0}) (fun _x hx ↦ φ.map_eq_zero_iff.1 hx) k := by
  have step1 : TopPair.singularHomologyMap (R := BU) φ.complZeroPairIso.hom k =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (TopCat.ofHom (ContinuousMap.ofClass (φ : V →L[ℝ] W)))
          φ.mapsTo_compl_zero) BU k := by
    rw [ContinuousLinearEquiv.complZeroPairIso_hom]
  exact step1.trans (TauCeti.localHomologyMap_def BU (⟨⇑φ, φ.continuous⟩ : C(V, W)) _ k).symm

/-- In positive degree, the oriented local orientation of `V` selected by `ov` in the chart
`φ.trans L` is the transport along `φ.complZeroPairIso.symm` of the oriented local orientation of
`W` selected by `ov.map φ` in the chart `L`. -/
theorem orientedLocalOrientation_succ_map
    {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T1Space V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T1Space W]
    (φ : V ≃L[ℝ] W) {m : ℕ} (ov : Orientation ℝ V (Fin (m + 1)))
    (L : W ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :
    orientedLocalOrientation V (m + 1) ov (φ.trans L) =
      (orientedLocalOrientation W (m + 1) (ov.map (Fin (m + 1)) φ.toLinearEquiv) L).map
        φ.complZeroPairIso.symm := by
  set χ : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin (m + 1))) :=
    (φ.trans L).toHomeomorph.toOpenPartialHomeomorph
  set ψ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin (m + 1))) :=
    L.toHomeomorph.toOpenPartialHomeomorph
  have hχ : orientedLocalOrientation V (m + 1) ov (φ.trans L) =
      χ.localOrientationOfOrientedChart (Set.mem_univ 0)
        (ov.map (Fin (m + 1)) (φ.trans L).toLinearEquiv) finrank_euclideanSpace_fin := rfl
  have hψ : orientedLocalOrientation W (m + 1) (ov.map (Fin (m + 1)) φ.toLinearEquiv) L =
      ψ.localOrientationOfOrientedChart (Set.mem_univ 0)
        ((ov.map (Fin (m + 1)) φ.toLinearEquiv).map (Fin (m + 1)) L.toLinearEquiv)
        finrank_euclideanSpace_fin := rfl
  have hmap : ov.map (Fin (m + 1)) (φ.trans L).toLinearEquiv =
      (ov.map (Fin (m + 1)) φ.toLinearEquiv).map (Fin (m + 1)) L.toLinearEquiv :=
    Orientation.map_trans φ.toLinearEquiv L.toLinearEquiv ov
  rw [hχ, hψ, hmap]
  apply Subtype.ext
  rw [LocalOrientation.coe_map, ← ContinuousLinearEquiv.complZeroPairIso_symm]
  have hsymm := singularHomologyMap_complZeroPairIso_eq φ.symm (m + 1)
  rw [hsymm]
  have key : ∀ {y : V} (hy : φ.symm (0 : W) = y),
      (χ.localOrientationOfOrientedChart (Set.mem_univ y)
        ((ov.map (Fin (m + 1)) φ.toLinearEquiv).map (Fin (m + 1)) L.toLinearEquiv)
        finrank_euclideanSpace_fin).val =
      (TauCeti.localHomologyMap BU (⟨⇑φ.symm, φ.symm.continuous⟩ : C(W, V)) (S := {0})
        (T := {y}) (fun z hz ↦ φ.symm.toEquiv.injective (hz.trans hy.symm)) (m + 1)).hom
        (ψ.localOrientationOfOrientedChart (Set.mem_univ 0)
          ((ov.map (Fin (m + 1)) φ.toLinearEquiv).map (Fin (m + 1)) L.toLinearEquiv)
          finrank_euclideanSpace_fin).val := by
    intro y hy
    subst hy
    exact (OpenPartialHomeomorph.localHomologyMap_localOrientationOfOrientedChart
      (⟨⇑φ.symm, φ.symm.continuous⟩ : C(W, V)) ψ χ
      (Set.mem_univ _) (Set.mem_univ _)
      (by
        filter_upwards with y
        have hy : (φ.trans L) (φ.symm y) = L y := by
          rw [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.apply_symm_apply]
        exact hy)
      (by
        intro y hy
        have hy' : φ.symm y = φ.symm 0 := hy
        rw [map_zero] at hy'
        exact Set.mem_singleton_iff.mpr (φ.symm.map_eq_zero_iff.1 hy'))
      (ω := (ov.map (Fin (m + 1)) φ.toLinearEquiv).map (Fin (m + 1)) L.toLinearEquiv)
      (hE := finrank_euclideanSpace_fin)).symm
  exact key (map_zero φ.symm)

/-- In degree zero, the oriented local orientation of `V` selected by `ov` in the chart `φ.trans L`
is the transport along `φ.complZeroPairIso.symm` of the oriented local orientation of `W`
selected by `ov.map φ` in the chart `L`. -/
theorem orientedLocalOrientation_zero_map
    {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T1Space V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T1Space W]
    (φ : V ≃L[ℝ] W) (ov : Orientation ℝ V (Fin 0))
    (L : W ≃L[ℝ] EuclideanSpace ℝ (Fin 0)) :
    orientedLocalOrientation V 0 ov (φ.trans L) =
      (orientedLocalOrientation W 0 (ov.map (Fin 0) φ.toLinearEquiv) L).map
        φ.complZeroPairIso.symm := by
  classical
  haveI : T2Space V := (φ.trans L).toHomeomorph.isEmbedding.t2Space
  haveI : T2Space W := L.toHomeomorph.isEmbedding.t2Space
  -- unfold the zero-dimensional formula on both sides
  have hV : orientedLocalOrientation V 0 ov (φ.trans L) =
      if ov = positiveOrientation then
        localOrientationOfZeroDimChart (φ.trans L).toHomeomorph.toOpenPartialHomeomorph
          (Set.mem_univ (0 : V)) finrank_euclideanSpace_fin
      else
        -localOrientationOfZeroDimChart (φ.trans L).toHomeomorph.toOpenPartialHomeomorph
          (Set.mem_univ (0 : V)) finrank_euclideanSpace_fin := by
    simp only [orientedLocalOrientation]
  have hW : orientedLocalOrientation W 0 (ov.map (Fin 0) φ.toLinearEquiv) L =
      if ov.map (Fin 0) φ.toLinearEquiv = positiveOrientation then
        localOrientationOfZeroDimChart L.toHomeomorph.toOpenPartialHomeomorph
          (Set.mem_univ (0 : W)) finrank_euclideanSpace_fin
      else
        -localOrientationOfZeroDimChart L.toHomeomorph.toOpenPartialHomeomorph
          (Set.mem_univ (0 : W)) finrank_euclideanSpace_fin := by
    simp only [orientedLocalOrientation]
  -- the chart point class is carried by `φ.complZeroPairIso.symm`
  have hchart :
      (localOrientationOfZeroDimChart L.toHomeomorph.toOpenPartialHomeomorph
        (Set.mem_univ (0 : W)) finrank_euclideanSpace_fin).map φ.complZeroPairIso.symm =
      localOrientationOfZeroDimChart (φ.trans L).toHomeomorph.toOpenPartialHomeomorph
        (Set.mem_univ (0 : V)) finrank_euclideanSpace_fin :=
    TauCeti.localOrientationOfZeroDimChart_map _ _ (Set.mem_univ (0 : W)) (Set.mem_univ (0 : V))
      finrank_euclideanSpace_fin finrank_euclideanSpace_fin φ.complZeroPairIso.symm
  -- the two sign conditions agree
  have hsign : (ov.map (Fin 0) φ.toLinearEquiv = positiveOrientation) ↔ (ov = positiveOrientation) := by
    constructor
    · intro h
      rcases Orientation.eq_or_eq_neg_of_isEmpty ov with rfl | hneg
      · rfl
      · exfalso
        rw [hneg, Orientation.map_neg, Orientation.map_positiveOrientation_of_isEmpty] at h
        exact (Module.Ray.ne_neg_self (positiveOrientation : Orientation ℝ W (Fin 0))) h.symm
    · intro h
      rw [h, Orientation.map_positiveOrientation_of_isEmpty]
  rw [hV, hW]
  by_cases hv : ov = positiveOrientation
  · simp [hv, hchart]
  · simp [hv, hsign.not.mpr hv, LocalOrientation.map_neg, hchart]

/-- The oriented local orientation is natural in the space, in every degree. -/
theorem orientedLocalOrientation_map_all
    {V W : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T1Space V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T1Space W]
    (φ : V ≃L[ℝ] W) (d : ℕ) (ov : Orientation ℝ V (Fin d))
    (L : W ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    orientedLocalOrientation V d ov (φ.trans L) =
      (orientedLocalOrientation W d (ov.map (Fin d) φ.toLinearEquiv) L).map
        φ.complZeroPairIso.symm := by
  cases d with
  | zero => exact orientedLocalOrientation_zero_map φ ov L
  | succ m => exact orientedLocalOrientation_succ_map φ ov L

end Helpers

end HodgeAtoms
