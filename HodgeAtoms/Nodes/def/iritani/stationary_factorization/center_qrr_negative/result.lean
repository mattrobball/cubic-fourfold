module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist_public.qrrNormalizedTwist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.loop_coordinates
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_bigj_translation
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.geometric
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.dual
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.euler.api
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
local notation "eul" => gradedBundleEquivariantEulerClass F W V

/-- Stable comparison with the actual Euler-weighted big J coefficients when
the first Chern degree is concentrated at weight minus one. -/
theorem centerQrrJFunction_euler_coordinate
    (t : (qrrAdmissibleCompletion F 𝒜 h𝒜 pos bulkPos_strictMono wt).admissibleInputs)
    (ht : ∀ n, t.1.1 n = centerQrrFinsetInputStage ω (V := cohomologyPart F) φ deg U n)
    (u : W) (hu : (u : ℤ) = -1)
    (d : D) (L : ℕ) (k : ℤ) (b : J)
    (hdeg : ∀ v, v ≠ u → bundleFirstChernDegree F (V v) d = 0)
    (m : ↥U →₀ ℕ) (a : {u // Even (wt u)} →₀ ℕ) (s : Finset {u // Odd (wt u)})
    (ha : ∀ u h, a ⟨u,h⟩ = m u)
    (hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (wt u)}) ∈ s then 1 else 0) :
    let ρ := bundleFirstChernDegree F (V u)
    ∃ N : ℕ, ∀ n ≥ N, ∀ f : Poly D wt,
      Ideal.Quotient.mk (filtration ω wt pos n) f =
        loopCoord ω wt pos φ n k b
          (((qrrNormalizedTwist F 𝒜 h𝒜 pos bulkPos_strictMono wt W hW V).jFunction
            φ deg hφ t).1 n) →
      (polyBasis D wt).repr f ((L,d),(a,s)) =
        (-1 : ℂ) ^ ρ d * φ.repr ((twistedBigJCoefficient φ deg (dualVectors F φ) eul
          (fun r β x p => (inverseEulerTwistedCorrelator F W hW V r p).2 β x) d
          (m.embDomain (Function.Embedding.subtype _)) k).coeff
            (m.sum (fun u c => (c : ℤ) * bulkLam u.1) - L - ρ d)) b := by
  intro ρ
  refine centerQrrJFunction_coordinate F 𝒜 h𝒜 hW V φ deg hφ U t ht eul ρ (map_zero ρ)
    d L k b (eulerNormalizationWeight_neg_one F hW V d u hu hdeg) ?_ m a s ha hs
  intro i
  exact normalized_euler_dual_coord F hW V eul _ (dualVectors F φ i) (φ.coord b)
    (normalized_graded_euler F hW V)

end HodgeAtoms
