module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«649a0d19eadd9da193c153ff»
public import HodgeAtoms.Nodes.«def».iritani.master_center_branch_transform
public import HodgeAtoms.Nodes.«def».iritani.master_center_chern_gaussian
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_amplitude
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.q_phase
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.h_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.moments

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import Mathlib.RingTheory.LaurentSeries

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.ruling
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.hessian
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.effective
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_setup
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.glue.restrict_submonoid
import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_data_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_cone_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_supercomm
import Mathlib.Tactic
public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
namespace HodgeAtoms
open QRR

section

variable (Z : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom]
    (𝒜 : InvertibleSheaf Z.over.left) (h𝒜 : IsAmple Z.over.left 𝒜)
    {J : Type} [Fintype J] [LinearOrder J]
    (degree : J → ℕ)
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ)))

local notation "D" => (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z))
local notation "H" => (CohomologyRing Z)
local notation "ω" => (energyOnEffectiveNumericalClasses (SmoothProjectiveComplexVariety.structureMap Z) 𝒜)
local notation "wt" => (bulkWeightOfFinset degree U)
local notation "pos" => (bulkPos (U := U))

local notation "Coeff" => (variableRing Z 𝒜 pos wt)
set_option quotPrecheck false
local notation "Nov" => ↥(novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) 𝒜 h𝒜)

local notation "Λ" => (glueCurveGroup Z × ℤ)

/-- A supported family can be recovered at every effective index from
the admissible coefficients of its shifted signed series. -/
theorem masterCenterGaussian_read
    {M : ℕ} (φ : Module.Basis (Fin M) ℂ H)
    (K : AddSubmonoid (Λ × (↥U →₀ ℕ)))
    (mem : ∀ s : Λ × (↥U →₀ ℕ), s ∈ K ↔ s.1.1 ∈ D ∧ 0 ≤ s.1.2)
    (hK : ∀ g ∈ K, {fs : List (Λ × (↥U →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ K ∧ y ≠ 0) ∧ fs.sum = g}.Finite)
    (y : D × ℤ → (↥U →₀ ℕ) → ℤ → H)
    (hy : ∀ (x : D × ℤ) (m : ↥U →₀ ℕ), x.2 < 0 ∨ (∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b) → ∀ p, y x m p = 0)
    (out : Λ → (↥U →₀ ℕ) → ℤ → H)
    (hr : ∀ p b (Y : Λ → (↥U →₀ ℕ) → ℤ → H),
      (∀ (d : D) (l : ℤ), Y (d.val,l) = y (d,l)) →
      ∀ s : Λ × (↥U →₀ ℕ),
        (TwistSeries.ofFun (familyTwist wt K hK) fun g => φ.repr (Y g.1 g.2 p) b).coeff s =
          φ.repr (out s.1 s.2 p) b) :
    (fun z : D × ℤ => out (z.1.val,z.2)) = y := by
  have hodd (b : ↥U) : Odd (wt b) ↔ Odd ((degree (ofLex b.1).1 : ℤ)) := by
    rw [bulkWeightOfFinset_formula, Int.odd_iff, Int.odd_iff]
    omega
  funext z m p
  apply φ.repr.injective
  apply Finsupp.ext
  intro b
  let Y (l : Λ) := if h : l.1 ∈ D then y (⟨l.1,h⟩,l.2) else 0
  have eY (d : D) (l : ℤ) : Y (d.val,l) = y (d,l) := by simp [Y,d.property]
  have hp := hr p b Y eY ((z.1.val,z.2),m)
  simp only [TwistSeries.ofFun_coeff, eY] at hp
  refine hp.symm.trans ?_
  split
  · rfl
  · rename_i h
    have bad : z.2 < 0 ∨ ∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b := by
      by_contra! hh
      exact h ⟨(familyTwist_mem_K _ _ _ _).mpr ((mem _).mpr ⟨z.1.property,hh.1⟩),
        (familyTwist_good _ _ _ _).mpr fun u hu => hh.2 u ((hodd u).mp hu)⟩
    rw [hy z m bad p, map_zero, Finsupp.zero_apply]

end
end HodgeAtoms
