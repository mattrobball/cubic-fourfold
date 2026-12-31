module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Circle
public import TauCeti.Geometry.Hodge.Realification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api
@[expose] public section
open scoped DirectSum TensorProduct
open TauCeti TauCeti.Hodge
universe u
namespace HodgeAtoms.CircleAction
variable {W : Type u} [AddCommGroup W] [Module ℂ W]
variable {ω : Conjugation W}


namespace Bigrading



/-- The weight action commutes with the conjugation `ω`, because `conj z = z⁻¹` on the circle. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action.weight_action_conjugation"]
theorem complexWeightAction_conj (D : Bigrading W ω) (z : Circle) (x : W) :
    ω.toEquiv (D.complexWeightAction z x) = D.complexWeightAction z (ω.toEquiv x) := by
  have hstar (pq : ℤ × ℤ) :
      (starRingEnd ℂ) ((z : ℂ) ^ (pq.1 - pq.2)) = (z : ℂ) ^ (pq.2 - pq.1) := by
    rw [map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, inv_zpow', neg_sub]
  have hx : x ∈ ⨆ pq, D.piece pq := by
    rw [D.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  refine Submodule.iSup_induction D.piece
    (motive := fun y ↦
      ω.toEquiv (D.complexWeightAction z y) = D.complexWeightAction z (ω.toEquiv y)) hx
    (fun pq y hy ↦ ?_) (by simp) (fun y₁ y₂ hy₁ hy₂ ↦ by simp [hy₁, hy₂])
  have hconj : ω.toEquiv y ∈ D.piece (pq.2, pq.1) := by
    rw [← D.conj_piece pq]
    exact ⟨y, hy, rfl⟩
  rw [D.complexWeightAction_apply_of_mem z hy, map_smulₛₗ,
    D.complexWeightAction_apply_of_mem z hconj, hstar]


end Bigrading










end HodgeAtoms.CircleAction
