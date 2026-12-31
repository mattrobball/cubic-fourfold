module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The evaluated image of an algebraic section is nonzero at a complex point exactly when
the underlying scheme point lies in the algebraic nonvanishing locus of the section. -/
theorem evaluatedSection_ne_zero_iff_mem_nonvanishingLocus
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z, a z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))))
    [(PresheafOfModules.pushforward.{0} φ.hom).IsRightAdjoint]
    [(SheafOfModules.pushforward φ).IsRightAdjoint]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    [ContMDiffVectorBundle ω ℂ (generalAnalyticLineBundle Y N).Fiber 𝓘(ℂ, Fin d → ℂ)]
    (e : (SheafOfModules.pullback φ).obj N.obj ≅
      holomorphicSectionSheaf d (ComplexPoint Y) ℂ _ (generalAnalyticLineBundle Y N))
    (he : readsEvaluatedSectionCoefficient Y Y (𝟙 Y) d N.obj a φ
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj)
      (generalAnalyticLineBundle Y N) e)
    (V : Y.left.Opens) (s : Γ(N.obj, V)) (z : ComplexPoint Y) (hz : a z ∈ V) :
    TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y N).Fiber
        (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app N.obj ≫
          (SheafOfModules.pushforward φ).map e.hom).val.app (op V) s) ⟨z, hz⟩ ≠ 0 ↔
      Point.underlying (Point.map (𝟙 Y) z) ∈
        AlgebraicGeometry.Scheme.Modules.nonvanishingLocus N.obj s := by
  classical
  set T : N.obj ⟶ (SheafOfModules.pushforward φ).obj
      (holomorphicSectionSheaf d (ComplexPoint Y) ℂ _ (generalAnalyticLineBundle Y N)) :=
    (SheafOfModules.pullbackPushforwardAdjunction φ).unit.app N.obj ≫
      (SheafOfModules.pushforward φ).map e.hom with hT
  let i := (generalAnalyticLineBundle Y N).indexAt z
  have hz_base : z ∈ (generalAnalyticLineBundle Y N).baseSet i :=
    (generalAnalyticLineBundle Y N).mem_baseSet_at z
  have hz_chart : a z ∈
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i := by
    have hmem := hz_base
    rw [generalAnalyticLineBundle_baseSet Y N i] at hmem
    rw [ha z, Point.map_id]
    exact hmem
  let W : Y.left.Opens := V ⊓
    (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i
  have hWV : W ≤ V := inf_le_left
  have hWt : W ≤
      (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i := inf_le_right
  have hzW : a z ∈ W := ⟨hz, hz_chart⟩
  have hread := he i W hWt (N.obj.presheaf.map (homOfLE hWV).op s) z hzW
  have hcoord : ((generalAnalyticLineBundle Y N).localTriv i
      ⟨z, TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y N).Fiber (T.val.app (op W)
          (N.obj.presheaf.map (homOfLE hWV).op s)) ⟨z, hzW⟩⟩).2 =
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y N).Fiber (T.val.app (op W)
          (N.obj.presheaf.map (homOfLE hWV).op s)) ⟨z, hzW⟩ := by
    simp only [VectorBundleCore.localTriv_apply]
    exact (generalAnalyticLineBundle Y N).coordChange_self i z hz_base _
  change ((generalAnalyticLineBundle Y N).localTriv i
      ⟨z, TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y N).Fiber (T.val.app (op W)
          (N.obj.presheaf.map (homOfLE hWV).op s)) ⟨z, hzW⟩⟩).2 = _ at hread
  rw [hcoord] at hread
  change TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
      (generalAnalyticLineBundle Y N).Fiber
      (T.val.app (op W) (N.obj.val.map (homOfLE hWV).op s)) ⟨z, hzW⟩ = _ at hread
  rw [PresheafOfModules.naturality_apply T.val (homOfLE hWV).op s] at hread
  change TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
      (generalAnalyticLineBundle Y N).Fiber
      ((TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y N).Fiber).obj.map
        ((Opens.map a).map (homOfLE hWV)).op
        ((e.hom.val.app (op ((Opens.map a).obj V)))
          (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app N.obj).val.app
            (op V) s))) ⟨z, hzW⟩ = _ at hread
  have hmap := TauCeti.holomorphicSectionSheaf.map_apply (I := 𝓘(ℂ, Fin d → ℂ)) (F := ℂ)
    (V := (generalAnalyticLineBundle Y N).Fiber) ((Opens.map a).map (homOfLE hWV)).op
    ((e.hom.val.app (op ((Opens.map a).obj V)))
      (((SheafOfModules.pullbackPushforwardAdjunction φ).unit.app N.obj).val.app
        (op V) s)) ⟨z, hzW⟩
  rw [hmap] at hread
  have hxinc : TopologicalSpace.Opens.inclusion
      (leOfHom ((Opens.map a).map (homOfLE hWV))) ⟨z, hzW⟩ = ⟨z, hz⟩ :=
    Subtype.ext rfl
  rw [hxinc] at hread
  change TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
      (generalAnalyticLineBundle Y N).Fiber (T.val.app (op V) s) ⟨z, hz⟩ = _ at hread
  have hunderW : Point.underlying (Point.map (𝟙 Y) z) ∈ W := by
    rw [← ha z]
    exact hzW
  have hzW_an : Point.map (𝟙 Y) z ∈ Point.overOpen W := hunderW
  have heval_iff := Point.mem_overOpen_basicOpen_iff_evaluate_ne_zero
    (AlgebraicGeometry.Scheme.Modules.trivializationCoordinate N.obj
      ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i)
      (homOfLE hWt) (N.obj.presheaf.map (homOfLE hWV).op s))
    (Point.map (𝟙 Y) z) hzW_an
  have hlocusW : AlgebraicGeometry.Scheme.Modules.nonvanishingLocus N.obj
        (N.obj.presheaf.map (homOfLE hWV).op s) =
      Y.left.basicOpen
        (AlgebraicGeometry.Scheme.Modules.trivializationCoordinate N.obj
          ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i)
          (homOfLE hWt) (N.obj.presheaf.map (homOfLE hWV).op s)) :=
    AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_eq_basicOpen
      ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i)
      (homOfLE hWt) (N.obj.presheaf.map (homOfLE hWV).op s)
  have hlocus_map : AlgebraicGeometry.Scheme.Modules.nonvanishingLocus N.obj
        (N.obj.presheaf.map (homOfLE hWV).op s) =
      W ⊓ AlgebraicGeometry.Scheme.Modules.nonvanishingLocus N.obj s :=
    AlgebraicGeometry.Scheme.Modules.nonvanishingLocus_map (homOfLE hWV) s
  have hmem_iff : Point.underlying (Point.map (𝟙 Y) z) ∈
        AlgebraicGeometry.Scheme.Modules.nonvanishingLocus N.obj s ↔
      Point.evaluate W
        (AlgebraicGeometry.Scheme.Modules.trivializationCoordinate N.obj
          ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i)
          (homOfLE hWt) (N.obj.presheaf.map (homOfLE hWV).op s))
        (Point.map (𝟙 Y) z) ≠ 0 := by
    constructor
    · intro hmem
      have hmemW : Point.underlying (Point.map (𝟙 Y) z) ∈
          AlgebraicGeometry.Scheme.Modules.nonvanishingLocus N.obj
            (N.obj.presheaf.map (homOfLE hWV).op s) := by
        rw [hlocus_map]
        exact ⟨hunderW, hmem⟩
      rw [hlocusW] at hmemW
      exact heval_iff.mp hmemW
    · intro hev
      have hmemW : Point.underlying (Point.map (𝟙 Y) z) ∈
          AlgebraicGeometry.Scheme.Modules.nonvanishingLocus N.obj
            (N.obj.presheaf.map (homOfLE hWV).op s) := by
        rw [hlocusW]
        exact heval_iff.mpr hev
      rw [hlocus_map] at hmemW
      exact hmemW.2
  have h1 : TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ
        (generalAnalyticLineBundle Y N).Fiber (T.val.app (op V) s) ⟨z, hz⟩ ≠ 0 ↔
      Point.evaluate W
        (AlgebraicGeometry.Scheme.Modules.trivializationCoordinate N.obj
          ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i)
          (homOfLE hWt) (N.obj.presheaf.map (homOfLE hWV).op s))
        (Point.map (𝟙 Y) z) ≠ 0 := by
    rw [hread]
  exact h1.trans hmem_iff.symm

end HodgeAtoms
