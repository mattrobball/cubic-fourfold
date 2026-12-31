module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_betti_homology_finiteness
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- Scalar extension commutes with the degree indexed direct sum of the actual Tau Ceti rational
singular cohomology groups on `ComplexPoint X`. The degreewise maps and equivalences are exactly
those supplied by `complexCoefficients`; the displayed formula records their native coefficient
map on the total direct sum. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison"]
noncomputable def smoothProjectiveTotalBettiCoefficientComparison
    (X : Over (Spec ↧ℂ))
    [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom] :
    let HQ : ℕ → ModuleCat ℚ := fun n ↦
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj
          (Opposite.op (TopCat.of (ComplexPoint X)))
    let HC : ℕ → ModuleCat ℂ := fun n ↦
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj
          (Opposite.op (TopCat.of (ComplexPoint X)))
    letI : ∀ n, Module ℚ (HC n) :=
      fun n ↦ Module.compHom (HC n) (algebraMap ℚ ℂ)
    {e : (ℂ ⊗[ℚ] DirectSum ℕ (fun n ↦ HQ n)) ≃ₗ[ℂ] DirectSum ℕ (fun n ↦ HC n) //
      ∀ (z : ℂ) (x : DirectSum ℕ (fun n ↦ HQ n)),
        e (z ⊗ₜ[ℚ] x) = z • DirectSum.lmap
          (fun n ↦ (@complexCoefficients.{0} (ComplexPoint X) inferInstance n).1.1) x} := by
  intro HQ HC
  classical
  have hfinite : ∀ n : ℕ,
      FiniteDimensional ℚ
        ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
          (ModuleCat.of ℚ (ULift.{0} ℚ))).obj
            (TopCat.of (ComplexPoint X))).homology n) :=
    HodgeAtoms.finiteDimensional_singularHomology_smoothProjectiveComplexPoint X
  letI : ∀ n, Module ℚ (HC n) := fun n ↦ Module.compHom (HC n) (algebraMap ℚ ℂ)
  let j : ∀ n, HQ n →ₗ[ℚ] HC n :=
    fun n ↦ (@complexCoefficients.{0} (ComplexPoint X) inferInstance n).1.1
  let comparison : ∀ n, (ℂ ⊗[ℚ] HQ n) ≃ₗ[ℂ] HC n := fun n ↦
    ((@complexCoefficients.{0} (ComplexPoint X) inferInstance n).2.2.2.1 hfinite).1.choose
  let e : (ℂ ⊗[ℚ] DirectSum ℕ (fun n ↦ HQ n)) ≃ₗ[ℂ] DirectSum ℕ (fun n ↦ HC n) :=
    (TensorProduct.directSumRight ℚ ℂ ℂ (fun n ↦ HQ n)).trans
      (DirectSum.congrLinearEquiv comparison)
  refine ⟨e, ?_⟩
  intro z x
  change e (z ⊗ₜ[ℚ] x) = z • DirectSum.lmap j x
  induction x using DirectSum.induction_on with
  | zero => simp [e]
  | of n y =>
      let coeff := @complexCoefficients.{0} (ComplexPoint X) inferInstance n
      have hβ := coeff.2.2.2.1 hfinite
      have hmap : (comparison n).toLinearMap = coeff.1.2 := hβ.1.choose_spec
      have hdegree : comparison n (z ⊗ₜ[ℚ] y) = z • j n y := by
        have h := coeff.2.2.1 y z
        change coeff.1.2
            (TensorProduct.comm ℚ (HQ n) ℂ (y ⊗ₜ[ℚ] z)) = z • coeff.1.1 y at h
        rw [TensorProduct.comm_tmul] at h
        rw [← hmap] at h
        simpa [j, comparison] using h
      change DirectSum.congrLinearEquiv comparison
        ((TensorProduct.directSumRight ℚ ℂ ℂ (fun n ↦ HQ n))
          (z ⊗ₜ[ℚ] DirectSum.lof ℚ ℕ (fun n ↦ HQ n) n y)) =
        z • DirectSum.lmap j (DirectSum.lof ℚ ℕ (fun n ↦ HQ n) n y)
      rw [TensorProduct.directSumRight_tmul_lof]
      change DirectSum.lmap (fun n ↦ (comparison n).toLinearMap)
        (DirectSum.lof ℂ ℕ (fun n ↦ ℂ ⊗[ℚ] HQ n) n (z ⊗ₜ[ℚ] y)) =
          z • DirectSum.lmap j (DirectSum.lof ℚ ℕ (fun n ↦ HQ n) n y)
      simp only [DirectSum.lmap_lof]
      change DirectSum.lof ℂ ℕ (fun n ↦ HC n) n (comparison n (z ⊗ₜ[ℚ] y)) =
        z • DirectSum.lof ℂ ℕ (fun n ↦ HC n) n (j n y)
      rw [hdegree]
      simp
  | add x y hx hy =>
      calc
        e (z ⊗ₜ[ℚ] (x + y)) = e (z ⊗ₜ[ℚ] x) + e (z ⊗ₜ[ℚ] y) := by
          simp [TensorProduct.tmul_add]
        _ = z • DirectSum.lmap j x + z • DirectSum.lmap j y := by rw [hx, hy]
        _ = z • DirectSum.lmap j (x + y) := by simp

end HodgeAtoms

end
