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
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.value_polynomial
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

/-- A graded frame turns homogeneous scalar coordinates into a vector and
a polynomial vector. The grading forces the regular tail to vanish. -/
theorem masterCenterGaussian_vectors
    {M : ℕ} [NeZero M] (φ : Module.Basis (Fin M) ℂ H)
    (deg : Fin M → ℕ) (cls : ∀ i, cohomologyPart Z (deg i))
    (hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (cohomologyPart Z) (deg i) (cls i))
    (T : ℤ) (p : Fin M → ℂ) (r : ℕ → Fin M → ℂ)
    (hp : ∀ b, T ≠ 2 - (deg b : ℤ) → p b = 0)
    (hr : ∀ (k : ℕ) b, T ≠ -(deg b : ℤ) - 2 * (k : ℤ) → r k b = 0) :
    ∃ (t : H) (v : Polynomial H),
      (∀ b, φ.repr t b = p b) ∧
      (∀ k b, φ.repr (v.coeff k) b = r k b) ∧
      (∀ a : ℕ, (a : ℤ) + T ≠ 2 → t a = 0) ∧
      (∀ k a : ℕ, (a : ℤ) + 2 * (k : ℤ) + T ≠ 0 → (v.coeff k) a = 0) := by
  classical
  let V (f : Fin M → ℂ) : H := ∑ i, f i • φ i
  have hv (f : Fin M → ℂ) (b : Fin M) : φ.repr (V f) b = f b := by
    simp [V, map_sum, φ.repr_self, Finsupp.single_apply]
  obtain ⟨v, hV⟩ := exists_polynomial_of_coordinates φ (fun k i (_ : Unit) => r k i)
    (fun _ => ⟨(-T).toNat + 1, fun k hk i => hr k i (by omega)⟩)
  have hb : ∀ i, ∃ c, φ i = DirectSum.of (cohomologyPart Z) (deg i) c :=
    fun i => ⟨cls i, hcls i⟩
  refine ⟨V p, v (), hv p, hV (), ?_, ?_⟩
  · intro a ha
    by_contra h
    obtain ⟨i, hi, hn⟩ := exists_repr_ne_zero_of_component φ deg hb (V p) a h
    exact hn ((hv p i).trans (hp i (by omega)))
  · intro k a ha
    by_contra h
    obtain ⟨i, hi, hn⟩ := exists_repr_ne_zero_of_component φ deg hb ((v ()).coeff k) a h
    exact hn ((hV () k i).trans (hr k i (by omega)))

end
end HodgeAtoms
