module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.Complex
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import TauCeti.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Finiteness.Small
import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.Topology.Compactness.Paracompact

@[expose] public section

open Bundle Set
open scoped Bundle Manifold

universe u v

noncomputable section

/-- For every n, p, finite-dimensional complex normed E with finrank n, complex manifold Y, and basis bW of the exterior-power model with the Mathlib induced norm, the operator-valued cotangent exterior transition is ContMDiffOn of class top on each overlap. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.holomorphic_transition_regularity.operator_valued_regularity"]
theorem HodgeAtoms.operatorValuedTransitionRegularity
    (n p : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (hn : Module.finrank ℂ E = n)
    (Y : Type v) [TopologicalSpace Y] [ChartedSpace E Y]
    [IsManifold (modelWithCornersSelf ℂ E) ⊤ Y]
    (bW : Module.Basis
      (Fin (Module.finrank ℂ (⋀[ℂ]^p (E →L[ℂ] ℂ)))) ℂ (⋀[ℂ]^p (E →L[ℂ] ℂ))) :
    let normCoordinates := bW.equivFun
    letI exteriorNorm : NormedAddCommGroup (⋀[ℂ]^p (E →L[ℂ] ℂ)) :=
      NormedAddCommGroup.induced _ _ normCoordinates normCoordinates.injective
    letI exteriorNormedSpace : NormedSpace ℂ (⋀[ℂ]^p (E →L[ℂ] ℂ)) :=
      NormedSpace.induced ℂ _ _ normCoordinates
    let I : ModelWithCorners ℂ E E := modelWithCornersSelf ℂ E
    letI tangentModule : ∀ y : Y,
        Module ℂ (TangentSpace (modelWithCornersSelf ℝ E) y) :=
      fun _ => inferInstanceAs (Module ℂ E)
    let _T := tangentBundleCore I Y
    let C : Y → Type _ := fun _ => ℂ
    let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) E
      (TangentSpace I : Y → Type _) ℂ C
    let F := E →L[ℂ] ℂ
    let W := ⋀[ℂ]^p F
    let ι := { e : Pretrivialization F
      (π F (fun y : Y => TangentSpace I y →L[ℂ] ℂ)) // e ∈ P.pretrivializationAtlas }
    let G : ι → ι → Y → W →ₗ[ℂ] W := fun i j y =>
      exteriorPower.map p (P.coordChange i.2 j.2 y).toLinearMap
    (∀ (i j : ι),
      ContMDiffOn I (𝓘(ℂ, W →L[ℂ] W)) ⊤
        (fun y : Y => LinearMap.toContinuousLinearMap (G i j y))
        (i.1.baseSet ∩ j.1.baseSet)) := by
  classical
  intro normCoordinates I _T C P F W ι G i j
  let exteriorNorm : NormedAddCommGroup W :=
    NormedAddCommGroup.induced _ _ normCoordinates normCoordinates.injective
  let exteriorNormedSpace : NormedSpace ℂ W := NormedSpace.induced ℂ _ _ normCoordinates
  let s : Set Y := i.1.baseSet ∩ j.1.baseSet
  have hcoord : ContMDiffOn I (𝓘(ℂ, F →L[ℂ] F)) ⊤
      (fun y => P.coordChange i.2 j.2 y) s := by
    refine (VectorPrebundle.contMDiffOn_contMDiffCoordChange
      (a := P) (IB := I) (n := ⊤) i.2 j.2).congr ?_
    intro y hy
    ext v
    rw [VectorPrebundle.contMDiffCoordChange_apply P i.2 j.2 hy v,
      P.coordChange_apply i.2 j.2 hy v]
  have hExterior : ContMDiff (𝓘(ℂ, F →L[ℂ] F)) (𝓘(ℂ, W →L[ℂ] W)) ⊤
      (fun A : F →L[ℂ] F => (exteriorPower.map p A.toLinearMap).toContinuousLinearMap) := by
    apply ContDiff.contMDiff
    apply contDiff_clm_apply_iff.mpr
    intro w
    let b := Module.finBasis ℂ F
    let bExterior := b.exteriorPower p
    let wedge := AlternatingMap.toContinuousAlternatingMap (exteriorPower.ιMulti ℂ p (M := F))
    have hBasis (T : Set.powersetCard (Fin (Module.finrank ℂ F)) p) :
        ContDiff ℂ ⊤ (fun A : F →L[ℂ] F => exteriorPower.map p A.toLinearMap (bExterior T)) := by
      simp only [bExterior, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
        exteriorPower.map_apply_ιMulti, Function.comp_def]
      have hVectors : ContDiff ℂ ⊤ (fun A : F →L[ℂ] F =>
          fun a : Fin p => A (b (Set.powersetCard.ofFinEmbEquiv.symm T a))) :=
        contDiff_pi.mpr fun a =>
          contDiff_id.clm_apply (contDiff_const (c := b (Set.powersetCard.ofFinEmbEquiv.symm T a)))
      simpa only [ContinuousAlternatingMap.coe_toContinuousMultilinearMap, wedge,
        AlternatingMap.coe_toContinuousAlternatingMap, ContinuousLinearMap.coe_coe,
        Function.comp_def] using
        wedge.toContinuousMultilinearMap.contDiff.comp hVectors
    have hExpand :
        (fun A : F →L[ℂ] F => (exteriorPower.map p A.toLinearMap).toContinuousLinearMap w) =
        (fun A => ∑ T, bExterior.repr w T • exteriorPower.map p A.toLinearMap (bExterior T)) := by
      funext A
      rw [LinearMap.coe_toContinuousLinearMap']
      calc
        exteriorPower.map p A.toLinearMap w =
            exteriorPower.map p A.toLinearMap (∑ T, bExterior.repr w T • bExterior T) :=
          congrArg _ (bExterior.sum_repr w).symm
        _ = _ := by simp only [map_sum, map_smul]
    rw [hExpand]
    exact ContDiff.sum fun T _ => (hBasis T).const_smul (bExterior.repr w T)
  exact hExterior.comp_contMDiffOn hcoord
