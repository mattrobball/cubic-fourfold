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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_change_props
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.curve_monomial_image.monomial_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation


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

/-- A continuous completion lift of a finite linear change of bulk variables
fixes every series whose only possible bulk monomial is the constant one. -/
theorem bulkLinearLift_fixed_of_bulk_support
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
    (y : degreewiseBulkCoordinateCompletion data.quotData)
    (hy : ∀ c mb, mb ≠ (0, ∅) → coneBulkCoefficient data c mb y = 0) :
    Lhom y = y := by
  classical
  apply sub_eq_zero.mp
  apply coneBulkCoefficient_separation data
  intro c mb
  let t := coneBulkCoefficient data c (0, ∅) y
  let p := (t ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ] (1 : Bulk[d])
  let u := degreewiseCompletionCanonicalMap data.quotData p
  have hu : Lhom u = u := by
    dsimp only [u, p]
    rw [hcanon, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]
  have hcoeff : ∀ i, coneBulkCoefficient data c i u = coneBulkCoefficient data c i y := by
    intro i
    dsimp only [u, p]
    rw [finiteConeBulkCoefficientCanonical, bulk_one_eq_tensorProduct_basis_zero d,
      coneTensorCoefficient_tmul, Module.Basis.repr_self, AddMonoidAlgebra.coeff_single]
    by_cases hi : i = (0, ∅)
    · subst i
      simp [t]
    · rw [hy c i hi, Finsupp.single_eq_of_ne hi, zero_smul]
  have hz : coneBulkCoefficient data c mb (Lhom (y - u)) = 0 :=
    coneBulkCoefficient_map_vanish j hj Mmat hM data hφ hcanon hcontrol
      (LinearMap.id : S →ₗ[ℂ] S) c mb (y - u) (fun i => by
        rw [LinearMap.id_apply, map_sub, hcoeff, sub_self])
  rw [map_sub, hu, map_sub, hcoeff] at hz
  rw [map_sub]
  exact hz

end HodgeAtoms
