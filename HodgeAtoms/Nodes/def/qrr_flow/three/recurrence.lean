module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

public import HodgeAtoms.Nodes.«def».qrr_flow.api

import HodgeAtoms.Nodes.«def».qrr_flow.index_pair.api
import HodgeAtoms.Nodes.«def».qrr_flow.three.insertion

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

open Stack

/-- One index insertion on constant maps acts by the corresponding Chern character at
the last mark. Summing over the possible weights and degrees differentiates the twist. -/
theorem qrrFlowThreePair_recurrence (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (a : Fin 3 → CohomologyRing F) (j r : ℕ) (hj : j ≤ TopologicalSpace.dim F.over.left) :
    letI : AlgebraicGeometry.IsIntegral (schemePower F.over 3).left :=
      (schemePower_projective_integral F 3).1
    letI : IsLocallyNoetherian (schemePower F.over 3).left :=
      (schemePower_projective_integral F 3).2.1
    letI : IsProjective (schemePower F.over 3).hom :=
      (schemePower_projective_integral F 3).2.2.1
    letI : LocallyOfFiniteType ((schemePower F.over 3).left ↘ Spec (.of ℂ)) :=
      (schemePower_projective_integral F 3).2.2.2.1
    let P := fun (a : Fin 3 → CohomologyRing F) (j r : ℕ) =>
        (((LinearMap.applyₗ' ℂ) (projectiveCycleClassTotal (schemePower F.over 3)
      (gwVirtualDimension F 3 0 - ∑ i : Fin 3, ((0 : Fin 3 → ℕ) i : ℤ) - (j : ℤ))
      (qrrFlowTwistedEvaluationCyclePart F W hW V 3 0 0 j r))).comp
      (totalMixedKroneckerPairing ℂ (TopCat.of (ComplexPoint (schemePower F.over 3)))))
      (externalCupProduct ℂ 3 (schemePowerProjTop F.over 3) a)
    ((r : ℂ) + 1) * P a j (r + 1) =
      ∑ k ∈ Finset.range (j + 1), ∑ α : W, twistParameter α k *
        P ![a 0, a 1, a 2 * bundleChernCharacter F (V α) k] (j - k) r := by
  classical
  intro P
  have hnat : Finset.range (j + 1) = insert 0 (Finset.Icc 1 j) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hnat, Finset.sum_insert (by simp)]
  simp only [twistParameter, ite_true, zero_mul, Finset.sum_const_zero, zero_add]
  have h := qrrFlowIndexPairing_derivative F 3 0 0 a hW V j r
  rw [qrrFlowIndexPairing_coeff] at h
  refine h.trans (Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun α _ => ?_)
  have e := qrrFlowThreePointIndex F hW V a j r hj k hk α
  rw [qrrFlowIndexPairing_coeff] at e
  exact e

end HodgeAtoms
