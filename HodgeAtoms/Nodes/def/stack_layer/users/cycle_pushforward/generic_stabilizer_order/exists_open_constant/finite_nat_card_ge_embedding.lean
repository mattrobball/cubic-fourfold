module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Fin.Embedding
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.SetTheory.Cardinal.NatCard

public section

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- A finite type has at least `m` elements exactly when `Fin m` embeds into it. -/
@[blueprint "finite_nat_card_ge_embedding"]
theorem finite_nat_card_ge_embedding {A : Type u} [Finite A] (m : ℕ) :
    m ≤ Nat.card A ↔ Nonempty (Fin m ↪ A) := by
  constructor
  · intro h
    let e : A ≃ Fin (Nat.card A) := Finite.equivFin A
    obtain ⟨f⟩ := Fin.nonempty_embedding_iff.mpr h
    exact ⟨f.trans e.symm.toEmbedding⟩
  · rintro ⟨f⟩
    have h := Nat.card_le_card_of_injective f f.injective
    simpa using h

end HodgeAtoms.Stack.IntegralSubstack
