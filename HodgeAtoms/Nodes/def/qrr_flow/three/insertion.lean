module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

public import HodgeAtoms.Nodes.«def».qrr_flow.api

public import HodgeAtoms.Nodes.«def».qrr_flow.index_pair

import HodgeAtoms.Nodes.«def».qrr_flow.three.cycle.api

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

open Stack

/-- A single weighted Chern insertion at degree zero acts at the last marking. -/
theorem qrrFlowThreePointIndex (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (a : Fin 3 → CohomologyRing F) (j r : ℕ) (hj : j ≤ TopologicalSpace.dim F.over.left)
    (k : ℕ) (hk : k ∈ Finset.Icc 1 j) (α : W) :
    qrrFlowIndexPairing F 3 0 0 a j
      (PowerSeries.coeff k (flowTwistSeries 3 0 W V α) *
        (qrrFlowTwistingOperationTotal 3 0 W hW V (j-k)).coeff r).val =
      twistParameter α k * qrrFlowIndexPairing F 3 0 0
        ![a 0, a 1, a 2 * bundleChernCharacter F (V α) k] (j-k)
        ((qrrFlowTwistingOperationTotal 3 0 W hW V (j-k)).coeff r).val := by
  obtain ⟨E, s, hs, hV, ⟨e⟩⟩ := qrrFlowZero_model F (V α)
  exact qrrFlowZero_pairing F V a j hj k hk α
    ((qrrFlowTwistingOperationTotal 3 0 W hW V (j-k)).coeff r) E s hs hV e

end HodgeAtoms
