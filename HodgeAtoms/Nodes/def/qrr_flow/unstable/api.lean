module

public import HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
import all HodgeAtoms.Nodes.«def».qrr_flow.qrr_flow
public import HodgeAtoms.Nodes.«def».qrr_flow.api

/-!
# API for the unstable degree-zero component of the flow twisted correlators

Unfolding-based companion API for `HodgeAtoms.Nodes.«def».qrr_flow.unstable`: the defining
equality of the numerical-class flow twisted correlator as a sum over represented homology
classes, and the vanishing of a flow twisted evaluation cycle part when the virtual fundamental
class vanishes in every degree.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms

open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

/-- The numerical-class flow correlator applied to insertions is the sum of the fixed-class
correlators over the represented homology classes. -/
theorem qrrFlowTwistedCorrelator_snd_apply_eq_sum
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ) (b : Fin n → ℕ)
    (d : effectiveNumericalCurveClasses F.structureMap)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
    (qrrFlowTwistedCorrelator F W hW V n b).2 d a =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrFlowTwistedCorrelator F W hW V n b).1 β a := by
  classical
  have hmap : (qrrFlowTwistedCorrelator F W hW V n b).2 d =
      ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
        (qrrFlowTwistedCorrelator F W hW V n b).1 β := rfl
  rw [hmap]
  simp only [FunLike.coe_sum, Finset.sum_apply]

/-- If the virtual fundamental class vanishes in every degree, each flow twisted evaluation
cycle part vanishes. -/
theorem qrrFlowTwistedEvaluationCyclePart_eq_zero_of_virtualFundamentalClass_zero
    (F : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over))
    (b : Fin n → ℕ) (j r : ℕ)
    (h : ∀ m : ℤ, virtualFundamentalClass F n β m = 0) :
    qrrFlowTwistedEvaluationCyclePart F W hW V n β b j r = 0 := by
  classical
  unfold qrrFlowTwistedEvaluationCyclePart
  dsimp only
  simp only [h, map_zero]

end HodgeAtoms
