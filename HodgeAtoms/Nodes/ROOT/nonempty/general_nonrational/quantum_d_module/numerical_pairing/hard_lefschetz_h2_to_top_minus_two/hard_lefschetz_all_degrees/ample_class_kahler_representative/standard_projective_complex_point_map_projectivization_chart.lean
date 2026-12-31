module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Geometry.Manifold.Diffeomorph
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Topology.ComplexProjectiveSpace.Projectivization

import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Projectivization
import TauCeti.Analysis.Calculus.ContDiff.FinInsertNth
import HodgeConjecture.Lemmas.AlgebraicGeometry.Hodge.HolomorphicPoincare
import Oka.Polynomial

public section

open AlgebraicGeometry
open scoped ContDiff Manifold

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry.ComplexPoint AlgebraicGeometry.Point
open AlgebraicGeometry.ComplexProjectiveSpace Topology

/-- The homogeneous-coordinate map from one standard affine chart of projective space to its
scheme-theoretic complex points is holomorphic. -/
@[blueprint "standard_projective_complex_point_map_projectivization_chart_holomorphic"]
theorem standardProjectiveComplexPointMapProjectivizationChartHolomorphic (n : ℕ)
    [SmoothOfRelativeDimension n
      (CategoryTheory.Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))).hom]
    (i : Fin (n + 1)) :
    ContMDiff 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) ω
      (fun z : Fin n → ℂ ↦
        AlgebraicGeometry.ComplexProjectiveSpace.projectivizationToComplexPoint
          (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n
            (TauCeti.ComplexProjectiveSpace.affineParam i z))) := by
  let v (z : Fin n → ℂ) := Fin.insertNth (α := fun _ ↦ ℂ) i 1 z
  have hv : ContDiff ℂ ω v :=
    ContDiff.finInsertNth (F := fun _ ↦ ℂ) i contDiff_const contDiff_id
  let A := Over.mk (complexAffineSpace (Fin (n + 1)) ↘ Spec ↧ℂ)
  let X := Over.mk (ProjectiveSpace.toBase (Fin (n + 1)) (Spec ↧ℂ))
  let g : A ⟶ X := Over.homMk (chartAffineToProjectiveSpace i)
    (chartAffineToProjectiveSpace_over i)
  let p := (affineSpaceEquiv (Fin (n + 1))).symm
  let F : (Fin (n + 1) → ℂ) → ComplexPoint X := fun w ↦ Point.map g (p w)
  have he : (fun z : Fin n → ℂ ↦ projectivizationToComplexPoint
      (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization n
        (TauCeti.ComplexProjectiveSpace.affineParam i z))) = F ∘ v := by
    funext z
    rw [TauCeti.ComplexProjectiveSpace.homeomorphProjectivization_affineParam,
      Projectivization.affineChart_symm_apply, projectivizationToComplexPoint_mk]
    have hi : v z i = 1 := Fin.insertNth_apply_same _ _ _
    let u : {w : CoordinateSpace n // w i ≠ 0} := ⟨v z, hi ▸ one_ne_zero⟩
    have hrat : vectorChartRatios i u = v z := by
      rw [vectorChartRatios.eq_def]
      simp only [u, hi, inv_one, one_smul]
    have h := chartVectorToComplexPoint_eq i u
    rw [vectorChartToAffinePoint.eq_def, Function.comp_apply, hrat,
      chartAffineComplexPointMap.eq_def] at h
    exact h.symm
  rw [he]
  suffices hF : ContMDiff 𝓘(ℂ, Fin (n + 1) → ℂ) 𝓘(ℂ, Fin n → ℂ) ω F from
    hF.comp hv.contMDiff
  intro w
  have hc : Continuous F := (Point.continuous_map g).comp (continuous_affineSpaceEquiv_symm _)
  refine contMDiffAt_iff.mpr ⟨hc.continuousAt, ?_⟩
  -- On a principal neighbourhood every regular section is a quotient of polynomials.
  have hreg (U : A.left.Opens) (s : Γ(A.left, U)) (hw : p w ∈ overOpen U) :
      AnalyticAt ℂ (fun y ↦ Point.evaluate U s (p y)) w := by
    obtain ⟨f, hf, hwf⟩ := (isAffineOpen_top (complexAffineSpace (Fin (n + 1)))).exists_basicOpen_le
      (V := U) ⟨(p w).underlying, hw⟩ trivial
    let t := A.left.presheaf.map (homOfLE hf).op s
    obtain ⟨k, a, h⟩ := exists_evaluate_basicOpen_eq_div (X := A)
      (isAffineOpen_top (complexAffineSpace (Fin (n + 1)))) f t
    have htop (b : Γ(A.left, ⊤)) : AnalyticAt ℂ (fun y ↦ Point.evaluate ⊤ b (p y)) w := by
      apply ((affineGlobalPolynomial (n := Fin (n + 1)) b).analyticAt_eval w).congr
      exact Filter.Eventually.of_forall fun y ↦
        (evaluate_affineSpaceEquiv_symm_top (n := Fin (n + 1)) b y).symm
    have hne := (mem_overOpen_basicOpen_iff_evaluate_ne_zero (X := A)
      (U := ⊤) f (p w) trivial).mp hwf
    apply ((htop a).div ((htop f).pow k) (pow_ne_zero k hne)).congr
    have hopen := isOpen_affineSpaceEquiv_symm_preimage_overOpen_basicOpen
      (n := Fin (n + 1)) f
    filter_upwards [hopen.mem_nhds (x := w) hwf] with y hy
    exact ((Point.evaluate_res hf s (p y) hy).trans (h (p y) hy)).symm
  have ha : AnalyticAt ℂ (fun y ↦ localChart X n (F w) (F y)) w := by
    apply AnalyticAt.pi
    intro j
    let D := localEtaleCoordinates X n (F w)
    have hw := mem_localChart_source X n (F w)
    have hU : F w ∈ overOpen D.ambientCoordinateOpen := by
      simpa only [D, LocalEtaleCoordinates.ambientCoordinateOpen, Scheme.Opens.ι_image_top] using
        mem_coordinateNeighborhood_of_mem_localChart_source X n (F w) (F w) hw
    have hj := hreg (g.left ⁻¹ᵁ D.ambientCoordinateOpen)
      (g.left.app _ (D.ambientCoordinateSection j)) hU
    apply hj.congr
    filter_upwards [hc.continuousAt ((localChart X n (F w)).open_source.mem_nhds hw)] with y hy
    exact (Point.evaluate_map g _ (D.ambientCoordinateSection j) (p y)).symm.trans
      (localChart_apply_component_eq_evaluate X n (F w) (F y) hy j).symm
  rw [extChartAt_coe, extChartAt_coe_symm, chartAt_eq_localChart X n (F w)]
  simpa [Function.comp_def] using ha.contDiffAt.contDiffWithinAt (s := Set.range (𝓘(ℂ, Fin (n + 1) → ℂ)))

end HodgeAtoms
