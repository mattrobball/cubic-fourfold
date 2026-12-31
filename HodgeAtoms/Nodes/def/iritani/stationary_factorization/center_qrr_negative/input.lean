module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cone_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.qrr_correlator_flow
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopDegree.api
import Mathlib.Algebra.Polynomial.Eval.SMul

public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)
open scoped Classical TensorProduct DirectSum
namespace HodgeAtoms
open QRR

/-- The finite label input gives an admissible element of the completed
loop module for the given ample energy. -/
theorem exists_centerQrrFinsetInput (F : SmoothProjectiveComplexVariety)
    (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
    {J : Type} [LinearOrder J] (φ : J → CohomologyRing F) (deg : J → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (U : Finset (J ×ₗ (ℕ ×ₗ ℤ))) :
    ∃ t : (qrrAdmissibleCompletion F 𝒜 h𝒜 (bulkPos (U := U)) bulkPos_strictMono
        (bulkWeightOfFinset deg U)).admissibleInputs,
      ∀ n, t.1.1 n =
        centerQrrFinsetInputStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
          (V := cohomologyPart F) φ deg U n := by
  let ω := energyOnEffectiveNumericalClasses F.over.hom 𝒜
  let w := bulkWeightOfFinset deg U
  let pos := bulkPos (U := U)
  let y := centerQrrFinsetInputStage ω (V := cohomologyPart F) φ deg U
  have hdeg : y ∈ loopDegree (novikovDegree F) ω w pos (cohomologyPart F) 2 := by
    rw [mem_loopDegree_iff]
    exact ⟨centerQrrFinsetInputStage_loopTransition ω φ deg U,
      centerQrrFinsetInputStage_mem_loopStageDegree ω (novikovDegree F) φ deg hφ U⟩
  let t : variableLoop F 𝒜 pos w := ⟨y, Submodule.mem_iSup_of_mem 2 hdeg⟩
  refine ⟨⟨t, ?_⟩, fun _ => rfl⟩
  apply (mem_admissibleInputs_iff F 𝒜 h𝒜 pos bulkPos_strictMono w t).mpr
  rw [mem_loopPositive_iff]
  exact ⟨centerQrrFinsetInputStage_mem_loopStagePositive ω φ deg U, hdeg,
    centerQrrFinsetInputStage_zero ω φ deg U⟩

/-- Specializing the scaling parameter at one preserves the signed
permutation law of the correlator flow. -/
theorem QRR.twistedCorrelators_perm (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
    (m : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (v : Fin m → I)
    (k : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    twistedCorrelators F hW V m d (fun i => φ (v (σ i))) (k ∘ σ) =
      bulkKoszulSign (fun i => (deg (v i) : ℤ)) σ •
        twistedCorrelators F hW V m d (fun i => φ (v i)) k := by
  obtain ⟨C,hC,_,_,hs,_⟩ := qrrCorrelatorFlow F hW V φ deg hφ
  rw [← (hC m d (k ∘ σ) _).2, ← (hC m d k _).2, hs m d k v σ, Polynomial.eval_smul]

end HodgeAtoms
