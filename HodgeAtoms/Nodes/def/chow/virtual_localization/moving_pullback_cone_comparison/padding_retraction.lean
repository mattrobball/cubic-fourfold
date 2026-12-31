module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A bundle is a direct summand of each of its paddings. -/
theorem exists_stackPadding_retraction {Z : StackInGroupoids.{u}}
    (E : StackFiniteLocallyFreeModule Z) (n : ℕ) :
    ∃ (i : E.carrier ⟶ (stackPadding E n).carrier) (q : (stackPadding E n).carrier ⟶ E.carrier),
      i ≫ q = 𝟙 _ := by
  induction n with
  | zero =>
    rw [stackPadding_zero]
    exact ⟨𝟙 _, 𝟙 _, Category.id_comp _⟩
  | succ n ih =>
    obtain ⟨i, q, hi⟩ := ih
    obtain ⟨_, q', _, s, _, hs, _, _⟩ := stackPadding_succ_splitting E n
    exact ⟨i ≫ s, q' ≫ q, by rw [Category.assoc, ← Category.assoc s, hs, Category.id_comp, hi]⟩

end HodgeAtoms.Stack
