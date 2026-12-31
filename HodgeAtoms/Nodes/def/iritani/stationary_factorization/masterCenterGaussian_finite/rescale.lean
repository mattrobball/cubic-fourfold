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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cone_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.admissible_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.qrr_correlator_flow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.dual_matrices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.j_term_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.basis
import TauCeti.RingTheory.HahnSeries.Addition
import Mathlib.Algebra.Polynomial.Eval.SMul
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.scale_stage

public noncomputable section
open scoped TensorProduct

open AlgebraicGeometry AlgebraicTopology CategoryTheory TauCeti.AlgebraicGeometry
open scoped Classical DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms
open QRR

section

variable (Z : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Z.over.left) Z.over.hom]
    (𝒜 : InvertibleSheaf Z.over.left) (h𝒜 : IsAmple Z.over.left 𝒜)
    {J : Type} [Fintype J] [LinearOrder J] (ψ : Module.Basis J ℂ (CohomologyRing Z))
    (degree : J → ℕ) (hψ : ∀ i, ψ i ∈ DirectSum.summand ℂ (cohomologyPart Z) (degree i))
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ)))

local notation "D" => (effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.structureMap Z))
local notation "H" => (CohomologyRing Z)
local notation "ω" => (energyOnEffectiveNumericalClasses (SmoothProjectiveComplexVariety.structureMap Z) 𝒜)
local notation "wt" => (bulkWeightOfFinset degree U)
local notation "pos" => (bulkPos (U := U))

/-- The ordinary J stage is invariant under a change of enumeration and
rescaling by nonzero constants, with the input loop kept fixed. -/
theorem QRR.ordinaryJFunction_rescale (w : J → ℂˣ) {M : ℕ} (e : J ≃ Fin M)
    (hb : ∀ i, ((ψ.unitsSMul w).reindex e) i ∈
      DirectSum.summand ℂ (cohomologyPart Z) (degree (e.symm i)))
    (t : (qrrAdmissibleCompletion Z 𝒜 h𝒜 pos bulkPos_strictMono wt).admissibleInputs) :
    let ord := (qrrNormalizedTwist Z 𝒜 h𝒜 pos bulkPos_strictMono wt ∅ (Finset.notMem_empty 0)
        (fun α => absurd α.2 (Finset.notMem_empty α.1)))
    ord.jFunction ((ψ.unitsSMul w).reindex e) (degree ∘ e.symm) hb t =
      ord.jFunction ψ degree hψ t := by
  classical
  let φ := (ψ.unitsSMul w).reindex e
  let δ := degree ∘ e.symm
  have hφ (i : J) : φ (e i) = (w i : ℂ) • ψ i := by
    simp only [φ, Module.Basis.reindex_apply, e.symm_apply_apply,
      Module.Basis.unitsSMul_apply, Units.smul_def]
  have hd (i : J) : (w i : ℂ) • dualVectors Z φ (e i) = dualVectors Z ψ i := by
    rw [← dual_expansion ψ (dualVectors Z ψ) (cohomologyForm Z) (cohomologyForm_dual ψ)
      ((w i : ℂ) • dualVectors Z φ (e i)), Finset.sum_eq_single i]
    · rw [mul_smul_comm, ← smul_mul_assoc, ← hφ, cohomologyForm_dual,
        ite_eq_left rfl, one_smul]
    · intro j _ hj
      have hh := cohomologyForm_dual φ (e i) (e j)
      rw [hφ, smul_mul_assoc, map_smul, smul_eq_mul, ite_eq_right (e.injective.ne hj)] at hh
      rw [mul_smul_comm, map_smul, (mul_eq_zero.mp hh).resolve_left (w j).ne_zero,
        smul_zero, zero_smul]
    · exact fun h => (h (Finset.mem_univ _)).elim
  let W : (∅ : Finset ℤ) → FiniteLocallyFreeSheaf Z.scheme :=
    fun α => absurd α.2 (Finset.notMem_empty α.1)
  let corr := twistedCorrelators Z (Finset.notMem_empty 0) W
  obtain ⟨C,hC,_⟩ := qrrCorrelatorFlow Z (Finset.notMem_empty 0) W ψ degree hψ
  have hcorr (m : ℕ) (d : D) (k : Fin (m+1) → ℕ) (u : Fin m → J) (i : J) :
      corr (m+1) d (fun j => φ ((Fin.snoc (α := fun _ => Fin M) (e ∘ u) (e i)) j)) k =
        ((∏ j, (w (u j) : ℂ)) * (w i : ℂ)) •
          corr (m+1) d (fun j => ψ ((Fin.snoc (α := fun _ => J) u i) j)) k := by
    let a := Fin.snoc (α := fun _ => J) u i
    have he : (Fin.snoc (α := fun _ => Fin M) (e ∘ u) (e i)) = e ∘ a := by
      funext j
      cases j using Fin.lastCases <;> simp [a]
    have hp : (∏ j, (w (a j) : ℂ)) = (∏ j, (w (u j) : ℂ)) * (w i : ℂ) := by
      rw [Fin.prod_univ_castSucc]
      simp [a]
    unfold corr
    rw [he, ← (hC _ _ _ _).1, ← (hC _ _ _ _).1]
    simp only [Function.comp_apply, hφ]
    simp only [MultilinearMap.map_smul_univ (C _ d k) (fun j => (w (a j) : ℂ)) (fun j => ψ (a j)),
      RingHom.id_apply, hp, Polynomial.eval_smul]
    <;> rfl
  have ht := ((mem_admissibleInputs_iff Z 𝒜 h𝒜 pos bulkPos_strictMono wt _).mp t.2).2.1
  refine Subtype.ext (funext fun n => ?_)
  rw [qrrNormalizedTwist_jFunction_val, qrrNormalizedTwist_jFunction_val,
    jFamily_def, jFamily_def]
  exact jStage_rescale (novikovDegree Z) ω wt pos ψ degree w e corr hcorr n (t.1.1 n)
    (loopCoord_mem_stageParity Z (novikovDegree Z) ω wt pos ψ degree hψ t.1.1 ht n)
    (loopCoord_mem_stageParity Z (novikovDegree Z) ω wt pos φ δ hb t.1.1 ht n)
    (dualVectors Z ψ) (dualVectors Z φ) hd _ _

end
end HodgeAtoms
