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

import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.graph
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.rescale
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_function_on_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cone_coordinates
public noncomputable section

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

/-- Ordinary completed J coordinates on a finite alphabet are the
coefficients of a normalized primary and regular factorization. -/
theorem masterCenterGaussian_ordinary :
    ∀ (t' : (qrrAdmissibleCompletion Z 𝒜 h𝒜 pos bulkPos_strictMono wt).admissibleInputs)
          (y : D × ℤ → (↥U →₀ ℕ) → ℤ → H),
        (∀ (x : D × ℤ) (m : ↥U →₀ ℕ), x.2 < 0 ∨ (∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b) → ∀ p, y x m p = 0) →
        (∀ (d : D) (L : ℕ) (p : ℤ) (b : J)
          (m : ↥U →₀ ℕ) (a : {u // Even (wt u)} →₀ ℕ) (s : Finset {u // Odd (wt u)}),
          (∀ u h, a ⟨u,h⟩ = m u) →
          (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s then 1 else 0) →
          ∃ N : ℕ, ∀ n ≥ N, ∀ v : Poly D wt,
            Ideal.Quotient.mk (filtration ω wt pos n) v =
              loopCoord ω wt pos ψ n (p+1) b (((qrrNormalizedTwist Z 𝒜 h𝒜 pos bulkPos_strictMono wt ∅ (Finset.notMem_empty 0)
                  (fun α => absurd α.2 (Finset.notMem_empty α.1))).jFunction ψ degree hψ t').1 n) →
            (polyBasis D wt).repr v ((L,d),(a,s)) = ψ.repr (y (d,L) m p) b) →
        ∃ (t : D × ℤ → (↥U →₀ ℕ) → H) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial H),
        t 0 0 = 0 ∧ v 0 0 = Polynomial.C (1 : H) ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd ((degree (ofLex b.1).1 : ℤ)) ∧ 1 < m b) →
          t x m = 0 ∧ v x m = 0) ∧
        (∀ x m,
          let total := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actualNovikovGrading
            Z.over (TopologicalSpace.dim Z.over.left) x.1 - 2 * x.2 +
            (m.embDomain (Function.Embedding.subtype _)).sum (fun b count => (count : ℤ) *
              (2 - (degree (ofLex b).1 : ℤ) - 2 * ((ofLex (ofLex b).2).1 : ℤ)))
          (∀ a : ℕ, (a : ℤ) + total ≠ 2 → (t x m) a = 0) ∧
          (∀ n a : ℕ, (a : ℤ) + 2 * (n : ℤ) + total ≠ 0 → ((v x m).coeff n) a = 0)) ∧
        OrdinaryFourierSolutionValue Z (fun b : ↥U => (degree (ofLex b.1).1 : ℤ)) (fun d => (d, 0)) (fun _ => 1) t v
          y := by
  classical
  intro t y hy hcoord
  obtain ⟨w,u,hu,hone,_,hw⟩ := exists_unit_rescaling Z ψ degree hψ
  let e := Fintype.equivFin J
  let φ := (ψ.unitsSMul w).reindex e
  let deg := degree ∘ e.symm
  have hb : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart Z) (deg i) := by
    intro i
    rw [show φ i = ψ.unitsSMul w (e.symm i) from Module.Basis.reindex_apply ..]
    exact hw _
  choose cls hc using fun i => DirectSum.mem_summand.mp (hb i)
  have hcls : ∀ i, φ i = DirectSum.lof ℂ ℕ (cohomologyPart Z) (deg i) (cls i) :=
    fun i => (hc i).symm
  have hu' : deg (e u) = 0 := by simp [deg, hu]
  have hone' : φ (e u) = 1 := by simp only [φ, Module.Basis.reindex_apply, e.symm_apply_apply, hone]
  let : NeZero (Fintype.card J) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt (e u).isLt)⟩
  have hcone := ordinaryJFunction_mem_cone Z 𝒜 h𝒜 pos bulkPos_strictMono wt φ deg cls hcls
    (e u) hu' hone' hb t
  refine masterCenterGaussian_graph Z 𝒜 h𝒜 degree U φ deg cls hcls (e u) hu' hone' _ hcone y hy ?_
  intro d L p b m a s ha hs
  obtain ⟨N,hN⟩ := hcoord d L p (e.symm b) m a s ha hs
  refine ⟨N, fun n hn v hv => ?_⟩
  let ord := qrrNormalizedTwist Z 𝒜 h𝒜 pos bulkPos_strictMono wt ∅ (Finset.notMem_empty 0)
    (fun α => absurd α.2 (Finset.notMem_empty α.1))
  have hv0 : Ideal.Quotient.mk (filtration ω wt pos n) v =
      loopCoord ω wt pos φ n (p+1) b ((ord.jFunction φ deg hb t).1 n) :=
    hv.trans ((stageProjection_qrrLoopCoeffFamily Z 𝒜 pos wt φ deg hb
      (ord.jFunction φ deg hb t) n (p+1) b).trans
        (loopCoord_def ω wt pos φ n (p+1) b ((ord.jFunction φ deg hb t).1 n)).symm)
  have hj : ord.jFunction φ deg hb t = ord.jFunction ψ degree hψ t :=
    ordinaryJFunction_rescale Z 𝒜 h𝒜 ψ degree hψ U w e hb t
  rw [hj, show φ = (ψ.unitsSMul w).reindex e from rfl, loopCoord_rescale] at hv0
  let z : ℂˣ := w (e.symm b)
  have hv' := hN n hn ((z : ℂ) • v) (by
    change (z : ℂ) • (Ideal.Quotient.mk (filtration ω wt pos n) v) = _
    rw [hv0, smul_smul, show (z : ℂ) * ↑((w (e.symm b))⁻¹) = 1 from z.val_inv, one_smul])
  rw [map_smul, Finsupp.smul_apply] at hv'
  rw [show φ = (ψ.unitsSMul w).reindex e from rfl, Module.Basis.repr_reindex,
    Finsupp.equivMapDomain_apply, Module.Basis.repr_unitsSMul, Units.smul_def, ← hv',
    smul_smul, show (↑((w (e.symm b))⁻¹) : ℂ) * ↑z = 1 from z.inv_val, one_smul]

end
end HodgeAtoms
