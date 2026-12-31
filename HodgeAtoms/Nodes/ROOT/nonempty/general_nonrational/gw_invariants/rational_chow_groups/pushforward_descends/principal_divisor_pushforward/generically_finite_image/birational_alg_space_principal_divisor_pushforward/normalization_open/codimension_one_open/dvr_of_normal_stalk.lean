module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u

/-- The local ring of a Noetherian integral normal scheme at a point of codimension one
(a stalk of Krull dimension one) is a discrete valuation ring. -/
@[blueprint "birational_alg_space.codimension_one_open.dvr_of_normal_stalk"]
theorem birational_algSpace_codimension_one_open_dvr_of_normal_stalk
    (W : Scheme.{u}) [IsIntegral W] [IsNoetherian W]
    (hnormal : ∀ x : W, IsIntegrallyClosed (W.presheaf.stalk x))
    (y : W) (hy : ringKrullDim (W.presheaf.stalk y) = 1) :
    IsDiscreteValuationRing (W.presheaf.stalk y) := by
  have hnf : ¬ IsField (W.presheaf.stalk y) := by
    intro h
    have : Ring.KrullDimLE 0 (W.presheaf.stalk y) := by
      let := h.toField
      infer_instance
    have h0 := Ring.krullDimLE_iff.mp this
    rw [hy] at h0
    exact absurd h0 (by decide)
  have : Ring.KrullDimLE 1 (W.presheaf.stalk y) := Ring.krullDimLE_iff.mpr hy.le
  have huniq : ∃! P : Ideal (W.presheaf.stalk y), P ≠ ⊥ ∧ P.IsPrime := by
    refine ⟨IsLocalRing.maximalIdeal _, ⟨?_, inferInstance⟩, fun P hP => ?_⟩
    · exact fun h => hnf (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h)
    · exact IsLocalRing.eq_maximalIdeal
        (Ring.krullDimLE_one_iff_of_isPrime_bot.mp this P hP.1 hP.2)
  have key := (IsDiscreteValuationRing.TFAE (W.presheaf.stalk y) hnf).out 4 1
  exact key.mp (And.intro (hnormal y) huniq)

end HodgeAtoms.Stack
