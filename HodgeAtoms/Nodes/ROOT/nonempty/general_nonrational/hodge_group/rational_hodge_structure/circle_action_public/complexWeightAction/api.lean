module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Hodge.Realification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
@[expose] public section
open scoped DirectSum TensorProduct
open TauCeti TauCeti.Hodge
universe u
namespace HodgeAtoms.CircleAction
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
variable {ω : Conjugation W}


namespace Bigrading


/-- The weight action multiplies a vector of the `(p, q)` piece by `z ^ (p - q)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action.weight_action_component"]
theorem complexWeightAction_apply_of_mem (D : Bigrading W ω) (z : Circle)
    {pq : ℤ × ℤ} {x : W} (hx : x ∈ D.piece pq) :
    D.complexWeightAction z x = (z : ℂ) ^ (pq.1 - pq.2) • x := by
  have hdec : (LinearEquiv.ofBijective (DirectSum.coeLinearMap D.piece) D.isInternal).symm x =
      DirectSum.of (fun q ↦ D.piece q) pq ⟨x, hx⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    change x = DirectSum.coeLinearMap D.piece (DirectSum.of (fun q ↦ D.piece q) pq ⟨x, hx⟩)
    simp
  simp only [complexWeightAction, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.trans_apply]
  rw [← LinearEquiv.eq_symm_apply, map_smul, hdec, DFinsupp.mapRange.linearEquiv_apply]
  refine DFinsupp.ext fun q ↦ ?_
  by_cases hq : q = pq
  · subst hq
    simp [DFinsupp.mapRange_apply, LinearEquiv.smulOfUnit, Units.smul_def]
  · simp [DFinsupp.mapRange_apply, LinearEquiv.smulOfUnit, Units.smul_def,
      DirectSum.of_eq_of_ne _ _ _ hq]



end Bigrading










end HodgeAtoms.CircleAction
