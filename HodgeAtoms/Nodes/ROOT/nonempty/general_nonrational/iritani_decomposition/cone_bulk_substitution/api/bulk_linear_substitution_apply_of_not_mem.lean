module


public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution

public section

namespace HodgeAtoms

/-- A coordinate outside the selected labels is fixed by the linear substitution. -/
@[blueprint "bulk_linear_substitution_apply_of_not_mem"]
theorem bulkLinearSubstitution_apply_of_not_mem
    {R T : Type*} [Semiring R] [AddCommMonoid T] [Module R T] {L : ℕ}
    (b : {k : ℕ // 0 < k} → T) (j : Fin (L + 1) → {k : ℕ // 0 < k})
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) R)
    (k : {k : ℕ // 0 < k}) (hk : ¬ ∃ γ, j γ = k) :
    bulkLinearSubstitution b j M k = b k := by
  simp [bulkLinearSubstitution, hk]

end HodgeAtoms
