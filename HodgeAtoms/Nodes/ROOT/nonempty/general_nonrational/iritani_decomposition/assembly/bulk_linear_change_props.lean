module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficientLevel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import Mathlib.Tactic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_approx
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_tensor_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_approx_coeff

public section

open scoped TensorProduct DirectSum
open HodgeAtoms
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIdx[" d "]" => (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]
local notation "Bulk[" d "]" => NatBulkSuperPolynomialAlgebra ℂ d

/-- If all bulk coefficients at a fixed curve class vanish under a complex linear
functional, then the same holds for its image under a completion map induced by a bulk linear
substitution with canonical formula and truncation control. -/
theorem coneBulkCoefficient_map_vanish
    {S : Type} [CommRing S] [Algebra ℂ S]
    {GS : ℤ → Submodule ℂ S} {M : Type} [AddCommMonoid M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ} {L : ℕ}
    (j : Fin (L + 1) → Pos) (hj : Function.Injective j)
    (Mmat : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, Mmat β α ≠ 0 → d (j β) = d (j α))
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    {φ : Bulk[d] →ₐ[ℂ] Bulk[d]}
    (hφ : ∀ k : Pos,
      φ (natBulkGenerator ℂ d k) =
        bulkLinearSubstitution (natBulkGenerator ℂ d) j Mmat k)
    {Lhom : degreewiseBulkCoordinateCompletion data.quotData →ₐ[ℂ]
      degreewiseBulkCoordinateCompletion data.quotData}
    (hcanon : ∀ p : (S ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ] Bulk[d],
      Lhom (degreewiseCompletionCanonicalMap data.quotData p) =
        degreewiseCompletionCanonicalMap data.quotData
          (Algebra.TensorProduct.map
            (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ p))
    (hcontrol : ∀ n : ℕ, ∃ m : ℕ, ∀ x : degreewiseBulkCoordinateCompletion data.quotData,
      (∀ w : ℤ, (data.quotData.quotientTower w).limπ m
        (degreewiseCompletionComponent data.quotData x w) = 0) →
      ∀ w : ℤ, (data.quotData.quotientTower w).limπ n
        (degreewiseCompletionComponent data.quotData (Lhom x) w) = 0)
    {V : Type} [AddCommGroup V] [Module ℂ V] (f : S →ₗ[ℂ] V) (c₀ : M) (mb : BulkIdx[d])
    (y : degreewiseBulkCoordinateCompletion data.quotData)
    (hy : ∀ mb' : BulkIdx[d], f (coneBulkCoefficient data c₀ mb' y) = 0) :
    f (coneBulkCoefficient data c₀ mb (Lhom y)) = 0 := by
  classical
  obtain ⟨Sset, coeff, hraw⟩ :=
    coneTensorCoefficient_tensorMap_finite (S := S) (M := M) j hj Mmat hM φ hφ c₀ mb
  let Nmb : BulkIdx[d] → ℕ := fun mb' => coneBulkCoefficientLevel wt c₀ mb'
  obtain ⟨m0, hm0⟩ := hcontrol (Nmb mb)
  let Mlevel : ℕ := max m0 (Sset.sup Nmb)
  obtain ⟨p, hp⟩ := exists_canonicalMap_approx data.quotData y Mlevel
  have happrox_of_le : ∀ N : ℕ, N ≤ Mlevel → ∀ w : ℤ,
      (data.quotData.quotientTower w).limπ N
        (degreewiseCompletionComponent data.quotData
          (y - degreewiseCompletionCanonicalMap data.quotData p) w) = 0 := by
    intro N hN w
    rw [degreewiseCompletionComponent_sub]
    have hpw := hp w
    have hD : (data.quotData.quotientTower w).limπ Mlevel
        (degreewiseCompletionComponent data.quotData y w -
          degreewiseCompletionComponent data.quotData
            (degreewiseCompletionCanonicalMap data.quotData p) w) = 0 := by
      rw [map_sub, hpw, sub_self]
    have hcomp := TauCeti.ModuleTower.transitionOfLE_comp_limπ
      (F := data.quotData.quotientTower w) hN
    have h := LinearMap.congr_fun hcomp
      (degreewiseCompletionComponent data.quotData y w -
        degreewiseCompletionComponent data.quotData
          (degreewiseCompletionCanonicalMap data.quotData p) w)
    have hNzero : (data.quotData.quotientTower w).limπ N
        (degreewiseCompletionComponent data.quotData y w -
          degreewiseCompletionComponent data.quotData
            (degreewiseCompletionCanonicalMap data.quotData p) w) = 0 := by
      rw [← h, LinearMap.comp_apply, hD, map_zero]
    exact hNzero
  have hcoeff_eq : ∀ mb' ∈ Sset,
      coneTensorCoefficient (R := ℂ) (S := S) (M := M) d c₀ mb' p =
        coneBulkCoefficient data c₀ mb' y := by
    intro mb' hmb'
    have hle : Nmb mb' ≤ Mlevel :=
      le_trans (Finset.le_sup (f := Nmb) hmb') (le_max_right _ _)
    exact (coneBulkCoefficient_eq_tensorCoefficient_of_approx data c₀ mb' y p
      (happrox_of_le (Nmb mb') hle)).symm
  have hLapprox : ∀ w : ℤ,
      (data.quotData.quotientTower w).limπ (Nmb mb)
        (degreewiseCompletionComponent data.quotData
          (Lhom y - degreewiseCompletionCanonicalMap data.quotData
            (Algebra.TensorProduct.map
              (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ p)) w) = 0 := by
    intro w
    have hz := hm0 (y - degreewiseCompletionCanonicalMap data.quotData p)
      (happrox_of_le m0 (le_max_left _ _)) w
    have hsub : Lhom (y - degreewiseCompletionCanonicalMap data.quotData p) =
        Lhom y - degreewiseCompletionCanonicalMap data.quotData
          (Algebra.TensorProduct.map
            (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ p) := by
      rw [map_sub, hcanon p]
    rwa [hsub] at hz
  have hmain : coneBulkCoefficient data c₀ mb (Lhom y) =
      coneTensorCoefficient (R := ℂ) (S := S) (M := M) d c₀ mb
        (Algebra.TensorProduct.map
          (AlgHom.id ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ M)) φ p) :=
    coneBulkCoefficient_eq_tensorCoefficient_of_approx data c₀ mb (Lhom y) _ hLapprox
  rw [hmain, hraw p, map_sum]
  simp_rw [map_smul]
  refine Finset.sum_eq_zero fun mb' hmb' => ?_
  rw [hcoeff_eq mb' hmb', hy mb', smul_zero]

end HodgeAtoms
