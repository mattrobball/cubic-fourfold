module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.circle_action_public.complexWeightAction.api

public section

noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- The first conjunct of `dec_hodge_quotient`, in general form: a complex-linear
map between complexifications that sends every Hodge piece of `D` into the same
piece of `E` intertwines the complex weight actions for every `z : Circle`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.dec_hodge_quotient_equivariance"]
theorem dec_hodge_quotient_equivariance
    {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module ℚ V] [Module ℚ W]
    [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (D : RationalHodgeStructure V) (E : RationalHodgeStructure W)
    (f : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] W))
    (hf : ∀ pq : ℤ × ℤ, (D.piece pq).map f ≤ E.piece pq) :
    ∀ z : Circle,
      f.comp (D.complexWeightAction z).toLinearMap =
        (E.complexWeightAction z).toLinearMap.comp f := by
  intro z
  apply LinearMap.ext
  intro x
  have hx : x ∈ ⨆ pq, D.piece pq := by
    rw [D.isInternal.submodule_iSup_eq_top]
    exact Submodule.mem_top
  have hAction : f (D.complexWeightAction z x) =
      E.complexWeightAction z (f x) := by
    refine Submodule.iSup_induction D.piece
      (motive := fun w => f (D.complexWeightAction z w) =
        E.complexWeightAction z (f w))
      hx (fun pq w hw => ?_) (by simp only [map_zero])
      (fun a b ha hb => by simp only [map_add, ha, hb])
    have hw' : f w ∈ E.piece pq := hf pq ⟨w, hw, rfl⟩
    rw [D.complexWeightAction_apply_of_mem z hw, map_smul,
      E.complexWeightAction_apply_of_mem z hw']
  exact hAction

end HodgeAtoms

end
