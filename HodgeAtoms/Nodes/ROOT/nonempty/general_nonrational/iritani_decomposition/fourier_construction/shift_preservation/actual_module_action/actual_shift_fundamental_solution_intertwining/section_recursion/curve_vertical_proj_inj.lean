module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ComplexProjectiveSpace

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The map sending a projectivization point of `ℂ²` to the corresponding complex point of the
scheme-theoretic projective line is injective. -/
theorem seidelProjectivizationToComplexPoint_injective :
    Function.Injective (projectivizationToComplexPoint (n := 1)) := by
  intro p q hpq
  revert hpq q
  refine Projectivization.ind ?_ p
  intro v hv q hpq
  revert hpq
  refine Projectivization.ind ?_ q
  intro w hw hpq
  rw [projectivizationToComplexPoint_mk, projectivizationToComplexPoint_mk] at hpq
  have hchart : chartIntegralProj v hv = chartIntegralProj w hw := by
    have hleft := congrArg (fun z => z.left) hpq
    have hvleft : (vectorToComplexPoint v hv).left = vectorToProjectiveSpace v hv := by
      simp [vectorToComplexPoint]
    have hwleft : (vectorToComplexPoint w hw).left = vectorToProjectiveSpace w hw := by
      simp [vectorToComplexPoint]
    rw [hvleft, hwleft] at hleft
    have hsnd := congrArg
      (fun f : Spec (CommRingCat.of ℂ) ⟶
          ProjectiveSpace (Fin (1 + 1)) (Spec (CommRingCat.of ℂ)) =>
        f ≫ Limits.pullback.snd
          (Limits.terminal.from (Spec (CommRingCat.of ℂ)))
          (Limits.terminal.from (Proj (UniversalGrading 1)))) hleft
    simpa only [vectorToProjectiveSpace_toProj] using hsnd
  obtain ⟨i, hi⟩ := exists_coordinate_ne_zero v hv
  have hwi : w i ≠ 0 := by
    intro h0
    have hvne : coordinateEvaluationHom v (MvPolynomial.X i) ≠ 0 := by
      simpa [coordinateEvaluationHom_X] using hi
    have hweq : coordinateEvaluationHom w (MvPolynomial.X i) = 0 := by
      simpa [coordinateEvaluationHom_X] using h0
    have hvtop := chartIntegralProj_preimage_basicOpen v hv (MvPolynomial.X i)
      zero_lt_one (MvPolynomial.isHomogeneous_X _ _)
    have hwbot := chartIntegralProj_preimage_basicOpen w hw (MvPolynomial.X i)
      zero_lt_one (MvPolynomial.isHomogeneous_X _ _)
    rw [ite_eq_right hvne] at hvtop
    rw [hweq, ite_eq_left rfl] at hwbot
    rw [hchart] at hvtop
    exact bot_ne_top (hwbot.symm.trans hvtop)
  have hat : chartIntegralProjAt v i hi = chartIntegralProjAt w i hwi := by
    calc
      chartIntegralProjAt v i hi = chartIntegralProj v hv :=
        (chartIntegralProj_eq_chartIntegralProjAt v hv i hi).symm
      _ = chartIntegralProj w hw := hchart
      _ = chartIntegralProjAt w i hwi :=
        chartIntegralProj_eq_chartIntegralProjAt w hw i hwi
  let e := Proj.awayι (UniversalGrading 1) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X _ _) zero_lt_one
  have : IsOpenImmersion e := by
    simpa [e] using
      Proj.instIsOpenImmersionAwayι (UniversalGrading 1) (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X (ULift ℤ) i) zero_lt_one
  have hspec :
      Spec.map (CommRingCat.ofHom (awayCoordinateEvaluation v i hi)) =
        Spec.map (CommRingCat.ofHom (awayCoordinateEvaluation w i hwi)) := by
    apply (cancel_mono e).mp
    simpa [chartIntegralProjAt, e] using hat
  have hring : awayCoordinateEvaluation v i hi = awayCoordinateEvaluation w i hwi := by
    simpa using congrArg CommRingCat.Hom.hom ((Spec.map_inj).mp hspec)
  have hratio : ∀ j, v j * (v i)⁻¹ = w j * (w i)⁻¹ := by
    intro j
    have hφ := DFunLike.congr_fun hring (chartCoordinate i j)
    unfold chartCoordinate at hφ
    rw [awayCoordinateEvaluation_mk
        (hr := by simpa using MvPolynomial.isHomogeneous_X (ULift ℤ) j),
      awayCoordinateEvaluation_mk
        (hr := by simpa using MvPolynomial.isHomogeneous_X (ULift ℤ) j)] at hφ
    simpa [coordinateEvaluationHom_X] using hφ
  have hsmul : (v i * (w i)⁻¹) • w = v := by
    funext j
    calc
      ((v i * (w i)⁻¹) • w) j = (v i * (w i)⁻¹) * w j := rfl
      _ = v i * ((w i)⁻¹ * w j) := by ring
      _ = v i * (w j * (w i)⁻¹) := by ring
      _ = v i * (v j * (v i)⁻¹) := by rw [hratio j]
      _ = (v i * (v i)⁻¹) * v j := by ring
      _ = v j := by rw [mul_inv_cancel₀ hi, one_mul]
  exact (Projectivization.mk_eq_mk_iff' ℂ v w hv hw).2 ⟨v i * (w i)⁻¹, hsmul⟩

end HodgeAtoms
