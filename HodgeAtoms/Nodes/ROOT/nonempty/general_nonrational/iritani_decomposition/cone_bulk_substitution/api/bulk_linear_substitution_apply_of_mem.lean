module


public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution

public section

namespace HodgeAtoms

/-- The linear substitution sends an indexed coordinate to its corresponding matrix row when
the coordinate labels are distinct. -/
@[blueprint "bulk_linear_substitution_apply_of_mem"]
theorem bulkLinearSubstitution_apply_of_mem
    {R T : Type*} [Semiring R] [AddCommMonoid T] [Module R T] {L : ℕ}
    (b : {k : ℕ // 0 < k} → T) (j : Fin (L + 1) → {k : ℕ // 0 < k})
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) R) (hj : Function.Injective j)
    (γ : Fin (L + 1)) :
    bulkLinearSubstitution b j M (j γ) = ∑ β, M γ β • b (j β) := by
  simp [bulkLinearSubstitution, hj.eq_iff]

end HodgeAtoms
