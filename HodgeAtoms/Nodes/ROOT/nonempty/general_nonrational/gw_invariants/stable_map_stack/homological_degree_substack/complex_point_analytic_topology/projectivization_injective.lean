module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

@[expose] public section

open CategoryTheory Topology
open AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The map from the linear projectivization of `ℂ^{n+1}` to the complex points of `ℙ^n_ℂ`
sending the class of `v` to the point with homogeneous coordinates `v` is injective. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_point_analytic_topology.projectivization_injective"]
theorem projectivization_injective (n : ℕ) :
    Function.Injective
      (ComplexProjectiveSpace.projectivizationToComplexPoint (n := n)) := by
  open ComplexProjectiveSpace in
  intro p q hpq
  induction p using Projectivization.ind with | h v hv => ?_
  induction q using Projectivization.ind with | h w hw => ?_
  simp only [projectivizationToComplexPoint_mk] at hpq
  -- The two points agree as morphisms to the integral `Proj`.
  have hproj : chartIntegralProj v hv = chartIntegralProj w hw := by
    rw [← vectorToProjectiveSpace_toProj, ← vectorToProjectiveSpace_toProj]
    exact congrArg (fun z ↦ z.left ≫ Limits.pullback.snd
      (Limits.terminal.from (Spec ↧ℂ))
      (Limits.terminal.from (Proj (UniversalGrading n)))) hpq
  obtain ⟨i, hvi⟩ := exists_coordinate_ne_zero v hv
  -- Both points lie in the standard chart where `X_i ≠ 0`.
  have hwi : w i ≠ 0 := by
    intro hwi
    have hpre := congrArg
      (fun f ↦ f ⁻¹ᵁ Proj.basicOpen (UniversalGrading n) (MvPolynomial.X i)) hproj
    rw [chartIntegralProj_preimage_basicOpen v hv _ zero_lt_one
        (MvPolynomial.isHomogeneous_X _ i),
      chartIntegralProj_preimage_basicOpen w hw _ zero_lt_one
        (MvPolynomial.isHomogeneous_X _ i),
      coordinateEvaluationHom_X, coordinateEvaluationHom_X] at hpre
    simp only [hvi, hwi, ↓reduceIte] at hpre
    have hmem : IsLocalRing.closedPoint ℂ ∈ (⊤ : (Spec ↧ℂ).Opens) := trivial
    rw [hpre] at hmem
    exact hmem
  -- In that chart the two evaluation maps agree.
  have hev : awayCoordinateEvaluation v i hvi = awayCoordinateEvaluation w i hwi := by
    rw [chartIntegralProj_eq_chartIntegralProjAt v hv i hvi,
      chartIntegralProj_eq_chartIntegralProjAt w hw i hwi] at hproj
    unfold chartIntegralProjAt at hproj
    have : IsOpenImmersion (Proj.awayι (UniversalGrading n) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X (ULift ℤ) i) zero_lt_one) :=
      Proj.instIsOpenImmersionAwayι (UniversalGrading n) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
    rw [cancel_mono] at hproj
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hproj)
  -- Comparing the coordinate ratios `X_j / X_i` gives `w = (w i / v i) • v`.
  have hratio : ∀ j, w j * (w i)⁻¹ = v j * (v i)⁻¹ := by
    intro j
    have h := DFunLike.congr_fun hev (chartCoordinate i j)
    unfold chartCoordinate at h
    rw [awayCoordinateEvaluation_mk (d := 1) (hr := MvPolynomial.isHomogeneous_X _ j),
      awayCoordinateEvaluation_mk (d := 1) (hr := MvPolynomial.isHomogeneous_X _ j),
      coordinateEvaluationHom_X, coordinateEvaluationHom_X, pow_one, pow_one] at h
    exact h.symm
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨v i / w i, funext fun j ↦ ?_⟩
  have h := hratio j
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp at h ⊢
  linear_combination h

end HodgeAtoms
