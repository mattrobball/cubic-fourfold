module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure

public section

open scoped TensorProduct DirectSum

namespace HodgeAtoms

/-- The zero rational Hodge structure on the trivial space `Fin 0 → ℚ`: all pieces are `⊥`. -/
@[blueprint "cup_by_hodge_class_power_zero_structure"]
theorem cupByHodgeClassPowerZeroStructure :
    ∃ D : RationalHodgeStructure (Fin 0 → ℚ), ∀ pq : ℤ × ℤ, D.piece pq = ⊥ := by
  let D₀ : RationalHodgeStructure (Fin 0 → ℚ) :=
    { piece := fun _ => ⊥
      isInternal := by
        rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
        constructor
        · intro i
          exact disjoint_bot_left
        · have h : (⊥ : Submodule ℂ (ℂ ⊗[ℚ] (Fin 0 → ℚ))) = ⊤ := by
            ext x
            simp [Subsingleton.elim x 0]
          simp [h]
      finite_support := by simp
      conj_piece := by intro pq; simp }
  exact ⟨D₀, fun _ => rfl⟩

end HodgeAtoms
