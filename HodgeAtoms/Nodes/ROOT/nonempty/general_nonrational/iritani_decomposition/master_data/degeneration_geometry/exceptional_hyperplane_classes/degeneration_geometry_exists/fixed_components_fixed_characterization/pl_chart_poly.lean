module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart.api
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import Mathlib.RingTheory.TensorProduct.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))

/-- The chart coordinate `s = X₁/X₀` is transcendental over `ℂ`: polynomial evaluation at
`plChartS0` is bijective. -/
theorem plChartS0_aeval_bijective :
    Function.Bijective (Polynomial.aeval plChartS0 : Polynomial ℂ →ₐ[ℂ] Γ((PL).left, D0)) := by
  let φ : MvPolynomial (Fin 2) (ULift.{0} ℤ) →+* Polynomial ℂ :=
    MvPolynomial.eval₂Hom
      ((Int.castRingHom (Polynomial ℂ)).comp ULift.ringEquiv.toRingHom)
      (fun i : Fin 2 => if i = (0 : Fin 2) then (1 : Polynomial ℂ) else Polynomial.X)
  have hφ0 : φ (MvPolynomial.X (0 : Fin 2)) = 1 := by
    simp [φ]
  have hφ1 : φ (MvPolynomial.X (1 : Fin 2)) = Polynomial.X := by
    simp [φ]
  have hf : IsUnit (φ (MvPolynomial.X (0 : Fin 2))) := by
    rw [hφ0]
    exact isUnit_one
  let awayToPoly : HomogeneousLocalization.Away 𝒜
      (MvPolynomial.X (0 : Fin 2)) →+* Polynomial ℂ :=
    HomogeneousLocalization.Away.lift 𝒜 φ hf
  have hTA : awayToPoly plChartTA = Polynomial.X := by
    have hu : hf.unit = 1 := by
      apply Units.ext
      rw [IsUnit.unit_spec, hφ0]
      rfl
    rw [plChartTA_def, HomogeneousLocalization.Away.lift_mk, hφ1, hu]
    simp
  let awayAlg : HomogeneousLocalization.Away 𝒜
      (MvPolynomial.X (0 : Fin 2)) →ₐ[ℤ] Polynomial ℂ :=
    AlgHom.mk' awayToPoly (fun c x => by simp)
  let toPolyAlg : (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜
      (MvPolynomial.X (0 : Fin 2))) →ₐ[ℂ] Polynomial ℂ :=
    (Algebra.TensorProduct.liftEquivRight ℤ ℂ
      (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2)))
      (Polynomial ℂ)) awayAlg
  let ψSAlg : Γ((PL).left, D0) →ₐ[ℂ] Polynomial ℂ :=
    toPolyAlg.comp plChartPsiAlgEquiv.symm.toAlgHom
  have hψS : ψSAlg plChartS0 = Polynomial.X := by
    rw [← plChartPsiAlgEquiv_s0]
    change toPolyAlg (plChartPsiAlgEquiv.symm
      (plChartPsiAlgEquiv (1 ⊗ₜ[ℤ] plChartTA))) = Polynomial.X
    rw [AlgEquiv.symm_apply_apply]
    change toPolyAlg (1 ⊗ₜ[ℤ] plChartTA) = Polynomial.X
    simpa [toPolyAlg, Algebra.TensorProduct.liftEquivRight_apply, awayAlg] using hTA
  have hleft : ∀ p : Polynomial ℂ,
      ψSAlg (Polynomial.aeval plChartS0 p) = p := by
    intro p
    have h := Polynomial.aeval_algHom_apply ψSAlg plChartS0 p
    rw [hψS] at h
    rw [← h]
    exact Polynomial.aeval_X_left_apply p
  refine ⟨fun p q hpq => ?_, fun d => ?_⟩
  · calc p = ψSAlg (Polynomial.aeval plChartS0 p) := (hleft p).symm
      _ = ψSAlg (Polynomial.aeval plChartS0 q) := by rw [hpq]
      _ = q := hleft q
  · obtain ⟨p, hp⟩ := plChartS0_aeval_surjective d
    exact ⟨p, hp.symm⟩

end HodgeAtoms
