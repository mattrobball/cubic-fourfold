module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.MFDeriv.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.section_divisor_class_independent.fiber_divisor_resolved_class.section_divisor_chern_cap.section_chern_normal_slice.prime_section_normal_image.fderiv_not_mem_sq

public section

open AlgebraicGeometry CategoryTheory Manifold
open scoped AlgebraicGeometry Manifold ContDiff

namespace HodgeAtoms

/-- Evaluation of a regular function at complex points is holomorphic at a point of
its domain, in the chosen algebraic local chart. -/
theorem mdifferentiableAt_evaluate
    {U : Over (Spec (CommRingCat.of ℂ))} {n : ℕ} [SmoothOfRelativeDimension n U.hom]
    (u : ComplexPoint U) (W : U.left.Opens) (huW : u.underlying ∈ W)
    (c : Γ(U.left, W)) :
    MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) (fun x => Point.evaluate W c x) u := by
  have hAn : AnalyticAt ℂ
      (fun v : Fin n → ℂ => Point.evaluate W c ((ComplexPoint.localChart U n u).symm v))
      (ComplexPoint.localChart U n u u) := by
    apply ComplexPoint.analyticAt_localChart_symm_evaluate
    · exact (ComplexPoint.localChart U n u).map_source
        (ComplexPoint.mem_localChart_source U n u)
    · rw [(ComplexPoint.localChart U n u).left_inv
        (ComplexPoint.mem_localChart_source U n u)]
      exact huW
  refine (mdifferentiableAt_iff _ _).mpr ⟨?_, ?_⟩
  · have heq : ((fun v : Fin n → ℂ =>
          Point.evaluate W c ((ComplexPoint.localChart U n u).symm v)) ∘
          (ComplexPoint.localChart U n u)) =ᶠ[nhds u]
        (fun x => Point.evaluate W c x) := by
      filter_upwards [(ComplexPoint.localChart U n u).open_source.mem_nhds
        (ComplexPoint.mem_localChart_source U n u)] with x hx
      exact congrArg (Point.evaluate W c) ((ComplexPoint.localChart U n u).left_inv hx)
    exact (hAn.continuousAt.comp
      ((ComplexPoint.localChart U n u).continuousAt
        (ComplexPoint.mem_localChart_source U n u))).congr_of_eventuallyEq heq.symm
  · have hwrite : writtenInExtChartAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) u
        (fun x => Point.evaluate W c x) =
        fun v : Fin n → ℂ => Point.evaluate W c ((ComplexPoint.localChart U n u).symm v) := by
      funext v
      simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe,
        modelWithCornersSelf_coe, Function.comp_id, Function.id_comp]
      rfl
    rw [hwrite, (modelWithCornersSelf ℂ (Fin n → ℂ)).range_eq_univ,
      differentiableWithinAt_univ]
    exact hAn.differentiableAt

/-- If the germ of a regular function at a complex point lies outside the square of
the maximal ideal and the function vanishes at the point, then the manifold
differential of its evaluation at the point is nonzero. -/
theorem mfderiv_evaluate_ne_zero_of_germ_notMem_sq
    {U : Over (Spec (CommRingCat.of ℂ))} {n : ℕ} [SmoothOfRelativeDimension n U.hom]
    (u : ComplexPoint U) (W : U.left.Opens) (huW : u.underlying ∈ W)
    (c : Γ(U.left, W)) (hzero : Point.evaluate W c u = 0)
    (hgerm : U.left.presheaf.germ W u.underlying huW c ∉
      (IsLocalRing.maximalIdeal (U.left.presheaf.stalk u.underlying)) ^ 2) :
    mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) (fun x => Point.evaluate W c x) u ≠ 0 := by
  have hfderiv_ne : fderiv ℂ
      (fun v : Fin n → ℂ => Point.evaluate W c ((ComplexPoint.localChart U n u).symm v))
      (ComplexPoint.localChart U n u u) ≠ 0 := by
    intro hz
    exact hgerm (smooth_evaluate_fderiv_zero_mem_maximalIdeal_sq n U u W huW c hzero hz)
  intro h0
  apply hfderiv_ne
  have hmd := mdifferentiableAt_evaluate (n := n) u W huW c
  have hmf := hmd.mfderiv
  have hwrite : writtenInExtChartAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ) u
      (fun x => Point.evaluate W c x) =
      fun v : Fin n → ℂ => Point.evaluate W c ((ComplexPoint.localChart U n u).symm v) := by
    funext v
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt_coe,
      modelWithCornersSelf_coe, Function.comp_id, Function.id_comp]
    rfl
  have hpt : (extChartAt 𝓘(ℂ, Fin n → ℂ) u) u = ComplexPoint.localChart U n u u := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, Function.comp_apply]
    rfl
  rw [h0, hwrite, (modelWithCornersSelf ℂ (Fin n → ℂ)).range_eq_univ, fderivWithin_univ,
    hpt] at hmf
  ext v
  have h1 := DFunLike.congr_fun hmf ((tangentSpaceCastModel 𝓘(ℂ, Fin n → ℂ) u).symm v)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.zero_apply] at h1
  have h2 := congrArg (tangentSpaceCastModel 𝓘(ℂ) ((fun x => Point.evaluate W c x) u)) h1
  simp only [ContinuousLinearEquiv.apply_symm_apply, map_zero] at h2
  simp only [ContinuousLinearMap.zero_apply]
  exact h2.symm

end HodgeAtoms
