module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Hodge.Realification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.Bigrading
@[expose] public section
open scoped DirectSum TensorProduct
open TauCeti TauCeti.Hodge
universe u
namespace HodgeAtoms.CircleAction
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
variable {ω : Conjugation W}


namespace Bigrading

/-- The weight action of the circle on `W`: for `z : Circle`, the complex-linear automorphism
of `W` acting on the `(p, q)` piece by `z ^ (p - q)`, transported through the internal sum. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action.weight_circle_hom"]
noncomputable def complexWeightAction (D : Bigrading W ω) :
    Circle →* (W ≃ₗ[ℂ] W) where
  toFun z :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap D.piece) D.isInternal).symm.trans
      ((DFinsupp.mapRange.linearEquiv fun pq ↦
        (LinearEquiv.smulOfUnit ((Circle.toUnits z) ^ (pq.1 - pq.2)) :
          D.piece pq ≃ₗ[ℂ] D.piece pq)).trans
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap D.piece) D.isInternal))
  map_one' := by
    refine LinearEquiv.ext fun x ↦ ?_
    simp only [LinearEquiv.trans_apply]
    convert LinearEquiv.apply_symm_apply _ x using 2
    · refine DFinsupp.ext fun pq ↦ ?_
      erw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_apply]
      simp [LinearEquiv.smulOfUnit]
    · rfl
  map_mul' z w := by
    refine LinearEquiv.ext fun x ↦ ?_
    simp only [LinearEquiv.mul_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    congr 1
    refine DFinsupp.ext fun pq ↦ ?_
    -- `erw`: the `DFinsupp.mapRange` coercions only match up to instance unfolding
    erw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_apply,
      DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange.linearEquiv_apply,
      DFinsupp.mapRange_apply, DFinsupp.mapRange_apply]
    simp only [LinearEquiv.smulOfUnit, DistribMulAction.toLinearEquiv_apply, Units.smul_def]
    simp [mul_zpow, mul_smul]




end Bigrading










end HodgeAtoms.CircleAction
