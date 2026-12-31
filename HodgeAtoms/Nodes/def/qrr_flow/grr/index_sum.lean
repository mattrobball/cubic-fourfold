module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.Data.Finset.Sort

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.summand
public import HodgeAtoms.Nodes.«def».qrr_flow.index_pair

import HodgeAtoms.Nodes.«def».qrr_flow.grr.insertion.api
public import HodgeAtoms.Nodes.«def».qrr_flow.virtual_pair
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ample_degree_represented
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)
open scoped BigOperators

namespace HodgeAtoms

open QRR

open Stack

/-- Stability for each represented homology class of the numerical input. -/
theorem qrrFlowGRRStable (F : SmoothProjectiveComplexVariety)
    (n : ℕ) (d : effectiveNumericalCurveClasses F.over.hom) (hs : d ≠ 0 ∨ 2 ≤ n)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (hβ : β ∈ (representedStableMapHomologyClasses_finite F d).toFinset) :
    β ≠ 0 ∨ 3 ≤ n+1 := by
  rcases hs with hd | hn
  · obtain ⟨L, hL⟩ := exists_isAmple_of_smoothProjectiveComplexVariety F
    let : SecondCountableTopology (ComplexPoint F.over) := ComplexPoint.secondCountableTopology F.over
    exact .inl (representedStableMapHomologyClasses_ne_zero F L hL d hd β
      ((Set.Finite.mem_toFinset _).mp hβ))
  · exact .inr (by omega)

/-- Collect all represented virtual index insertions of each positive degree,
leaving the twist of the residual inverse degree as a common test. -/
theorem qrrFlowGRRIndexSum (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (n : ℕ) (d : effectiveNumericalCurveClasses F.over.hom)
    (b : Fin n → ℕ) (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)
    (α : W) (r p : ℕ) :
    (∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
      ∑ t ∈ Finset.Icc 1 p,
        if p ≤ (gwVirtualDimension F n β - ∑ i, (b i : ℤ)).toNat then
          qrrFlowIndexPairing F n β b a p
            (PowerSeries.coeff t (flowTwistSeries n β W V α) *
              (qrrFlowTwistingOperationTotal n β W hW V (p-t)).coeff r).val
        else 0) =
    ∑ t ∈ Finset.Icc 1 p, twistParameter α t *
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        let L := stableMapIndexChernCharacterTotal n β
          ((normalChartEtaleModule F.scheme).obj (V α).obj)
          (SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree F.scheme (V α)) t
        qrrFlowVirtualPairing F n β b a (p-t+t)
          ((qrrFlowTwistingOperationTotal n β W hW V (p-t)).coeff r).val
          (L (virtualFundamentalClass F n β).classes) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t ht => ?_
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp ht
  rw [Finset.mul_sum, Nat.sub_add_cancel h₂]
  refine Finset.sum_congr rfl fun β _ => ?_
  exact qrrFlowGRRInsertion F n β b a p V α t (by omega) _

end HodgeAtoms
