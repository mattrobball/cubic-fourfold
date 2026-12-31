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
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.qrr_cone_extension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_germ_stage
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Tactic
public noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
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

/-- The QRR topology has a basis of homogeneous two-sided ideals,
and its graded algebra satisfies the hypotheses of the formal ruling. -/
theorem QRR.qrrRing_ruling_admissible :
    letI g := qrrRingSupercommutative Z 𝒜 pos wt
    letI := qrrRingUniformSpace Z 𝒜 pos wt
    letI : GradedRing g.grading := g.graded
    (∀ V ∈ nhds (0 : Coeff), ∃ I : Ideal Coeff, I.IsTwoSided ∧ I.IsHomogeneous g.grading ∧
      IsOpen (I : Set Coeff) ∧ (I : Set Coeff) ⊆ V) ∧
    (∀ w, IsComplete (g.grading w : Set Coeff)) ∧
    (∀ c : ℂ, algebraMap ℂ Coeff c ∈ g.grading (0,0)) ∧
    (∀ w x, x ∈ g.grading (w,1) → x * x = 0) := by
  letI g := qrrRingSupercommutative Z 𝒜 pos wt
  letI := qrrRingUniformSpace Z 𝒜 pos wt
  letI : GradedRing g.grading := g.graded
  letI := qrrRingIsUniformAddGroup Z 𝒜 pos wt
  obtain ⟨hc,hb⟩ := qrrRing_topologyConditions Z 𝒜 pos wt
  refine ⟨?_, hc, ?_, ?_⟩
  · intro V hV
    obtain ⟨n,hn⟩ := hb V hV
    have hs : ∃ k, (qrrRingFiltration Z 𝒜 pos wt (k+1) : Set Coeff) ⊆ V := by
      cases n with
      | zero =>
        rw [qrrRingFiltration_zero] at hn
        exact ⟨0, fun _ _ => hn (Submodule.mem_top)⟩
      | succ n => exact ⟨n,hn⟩
    obtain ⟨k,hk⟩ := hs
    let I := qrrRingFiltration Z 𝒜 pos wt (k+1)
    refine ⟨I, ?_, qrrRingFiltration_isHomogeneous Z 𝒜 pos wt k, ?_, hk⟩
    · dsimp only [I]
      rw [qrrRingFiltration_succ]
      infer_instance
    · exact I.toAddSubgroup.isOpen_of_mem_nhds
        (qrrRingFiltration_succ_mem_nhds_zero Z 𝒜 pos wt k)
  · intro c
    have h1 : (1 : Coeff) ∈ qrrRingGrading Z 𝒜 pos wt (0,0) :=
      qrrRingGrading_one_mem Z 𝒜 pos wt
    rw [qrrRingSupercommutative_grading, Algebra.algebraMap_eq_smul_one]
    rw [qrrRingGrading_def, ite_eq_left (by simp)] at h1 ⊢
    exact Submodule.smul_mem _ c h1
  · intro w x hx
    have he : x * x = -(x * x) := by simpa using g.supercomm hx hx
    have hz : (2 : ℂ) • (x * x) = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp he
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end
end HodgeAtoms
