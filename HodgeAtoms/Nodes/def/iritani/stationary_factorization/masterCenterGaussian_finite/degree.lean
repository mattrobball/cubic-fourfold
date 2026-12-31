module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cone_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.energy_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_germ_stage
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.polyGrading.api
import Mathlib.Tactic

public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
namespace HodgeAtoms.QRR

variable (Z : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf Z.over.left) (h𝒜 : IsAmple Z.over.left 𝒜)
    {J : Type} [Fintype J] [LinearOrder J] (w : J → ℤ) (pos : J → ℕ)
local notation "D" => (effectiveNumericalCurveClasses Z.over.hom)
local notation "ω" => (energyOnEffectiveNumericalClasses Z.over.hom 𝒜)
local notation "R" => (variableRing Z 𝒜 pos w)

include h𝒜 in
/-- Each coordinate of the completion vanishes on degrees other than its own. -/
theorem coefficientRing_coordinate_degree (hpos : StrictMono pos) (i : PolyIndex D w)
    (A : R →ₗ[ℂ] ℂ)
    (hA : ∃ N : ℕ, ∀ n ≥ N, ∀ x f,
      Ideal.Quotient.mk (filtration ω w pos n) f = stageProjection (novikovDegree Z) ω w pos n x →
      A x = (polyBasis D w).repr f i) (x : R) (k : ℤ) (p : ZMod 2)
    (hx : x ∈ (qrrRingSupercommutative Z 𝒜 pos w).grading (k,p))
    (hi : polyDegree (novikovDegree Z) w i ≠ k) : A x = 0 := by
  have hx' := ((mem_qrrRing_grading_iff Z 𝒜 h𝒜 pos hpos w k p x).mp hx).2
  obtain ⟨y, rfl⟩ := (mem_ringDegree_iff Z 𝒜 h𝒜 pos hpos w k x).mp hx'
  obtain ⟨N, hN⟩ := hA
  obtain ⟨f, hf, he⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ _).mp
    (stageProjection_mem (novikovDegree Z) ω w pos N k y)
  rw [hN N le_rfl _ f he]
  clear he
  rw [polyGrading_piece_eq_span] at hf
  change (polyBasis D w).coord i f = 0
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨j,hj,rfl⟩ := hf
    have hji : j ≠ i := fun he => hi (he ▸ (show polyDegree (novikovDegree Z) w j = k from hj))
    simp [Module.Basis.coord_apply, Finsupp.single_apply, hji, Ne.symm hji]
  | zero => exact map_zero _
  | add _ _ _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul _ _ _ ha => rw [map_smul, ha, smul_zero]

end HodgeAtoms.QRR
