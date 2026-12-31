module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.input
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.comparison
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_nonneg.correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_supercomm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_parity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.correlator_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.correlator_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import Mathlib.Tactic

public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR

variable (F : SmoothProjectiveComplexVariety)
  (𝒜 : InvertibleSheaf F.over.left) (h𝒜 : IsAmple F.over.left 𝒜)
  {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
  {J : Type} [LinearOrder J] [Fintype J] (φ : Module.Basis J ℂ (CohomologyRing F))
  (deg : J → ℕ) (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart F) (deg i))
  (U : Finset (J ×ₗ (ℕ ×ₗ ℤ)))

local notation "D" => (effectiveNumericalCurveClasses F.over.hom)
local notation "ω" => energyOnEffectiveNumericalClasses F.over.hom 𝒜
local notation "wt" => bulkWeightOfFinset deg U
local notation "pos" => bulkPos (U := U)
local notation "tc" => twistCohomologyClass F hW V (-1)
local notation "rk" => (∏ α : W, equivariantEulerFactor α (-(bundleRank F (V α) : ℤ)))

/-- Coefficients of the actual completed QRR J-function on the finite
label input, given the Laurent dual and the signed Novikov weight. -/
theorem centerQrrJFunction_coordinate
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos bulkPos_strictMono wt).admissibleInputs)
    (ht : ∀ n, t.1.1 n = centerQrrFinsetInputStage ω (V := cohomologyPart F) φ deg U n)
    (e : LaurentPolynomial (CohomologyRing F)) (ρ : D → ℤ) (hρ : ρ 0 = 0)
    (d : D) (L : ℕ) (k : ℤ) (b : J)
    (hshift : eulerNormalizationWeight F hW V (Multiplicative.ofAdd d) =
      LaurentPolynomial.C ((-1 : ℂ) ^ (-(ρ d))) * LaurentPolynomial.T (-(ρ d)))
    (hY : ∀ i, AddMonoidAlgebra.map (φ.coord b).toAddMonoidHom
      (LaurentPolynomial.C (dualVectors F φ i) * e) * rk = polyInvLambdaToLaurent
        (∑ j ∈ Finset.range ((tc).natDegree+1),
          Polynomial.monomial j (φ.repr ((tc).coeff j * dualVectors F φ i) b)))
    (m : ↥U →₀ ℕ) (a : {u // Even (wt u)} →₀ ℕ) (s : Finset {u // Odd (wt u)})
    (ha : ∀ u h, a ⟨u,h⟩ = m u)
    (hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s then 1 else 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f : Poly D wt,
      Ideal.Quotient.mk (filtration ω wt pos n) f =
        loopCoord ω wt pos φ n k b
          (((qrrNormalizedTwist F 𝒜 h𝒜 pos bulkPos_strictMono wt W hW V).jFunction
            φ deg hφ t).1 n) →
      (polyBasis D wt).repr f ((L,d),(a,s)) =
        (-1 : ℂ) ^ ρ d * φ.repr ((twistedBigJCoefficient φ deg (dualVectors F φ) e
          (fun r β x p => (inverseEulerTwistedCorrelator F W hW V r p).2 β x) d
          (m.embDomain (Function.Embedding.subtype _)) k).coeff
            (m.sum (fun u c => (c : ℤ) * bulkLam u.1) - L - ρ d)) b := by
  let _ : Module ℚ (CohomologyRing F) := Module.compHom _ (algebraMap ℚ ℂ)
  obtain ⟨hω0,hfinite⟩ := ampleEnergy_nonneg_and_finite F.over.hom 𝒜 h𝒜
  obtain ⟨hbound,hcp,hc2⟩ := twistedCorrelators_facts F hW V φ deg hφ
  have hp (j : ↥U) : ((deg (bulkCls j.1) : ℤ) : ZMod 2) = (wt j : ℤ) := by
    rw [bulkWeightOfFinset_apply]
    apply (ZMod.intCast_eq_intCast_iff _ _ 2).mpr
    change _ % 2 = _ % 2
    omega
  have hP (n : ℕ) : IsSuperParity (stageParity (novikovDegree F) ω wt pos n) :=
    stageParity_isSuperParity _ _ _ _ n (qrrStage_supercomm F 𝒜 pos wt n)
  have hscale (r : ℕ) (x : Fin r → CohomologyRing F) (p : Fin r → ℕ) :
      (inverseEulerTwistedCorrelator F W hW V r p).2 d x =
        rk * (LaurentPolynomial.C ((-1 : ℂ) ^ (-(ρ d))) * LaurentPolynomial.T (-(ρ d))) *
          polyInvLambdaToLaurent (twistedCorrelators F hW V r d x p) := by
    rw [inverseEulerTwistedCorrelator_eq_qrr F W hW V, eulerNormalizationTwistedCorrelator_scaling,
      hshift]
  obtain ⟨N,hN⟩ := centerQrrBigJ_coordinate (novikovDegree F) ω (even_novikovDegree F)
    (map_add ω) hω0 (fun n => hfinite _) φ deg (dualVectors F φ) e
    (fun r β x p => (inverseEulerTwistedCorrelator F W hW V r p).2 β x)
    (twistedCorrelators F hW V) hcp hc2 hbound (twistedCorrelators_perm F hW V φ deg hφ)
    (dualVectors F φ) (tc).natDegree (fun j => (tc).coeff j) rk ρ hρ d L k b hscale hY U m wt pos hp
    (polyVar_mem_filtration_zero ω deg U) hP a s ha hs
  refine ⟨N, fun n hn f hf => hN n hn f ?_⟩
  rw [qrrNormalizedTwist_jFunction_val, jFamily_def, ht, centerQrrFinsetInputStage_def] at hf
  exact hf

end HodgeAtoms
