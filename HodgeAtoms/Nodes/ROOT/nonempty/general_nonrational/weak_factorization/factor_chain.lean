module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Logic.Relation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain_public.FactorChain

@[expose] public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms


/-- Chains compose. -/
theorem FactorChain.trans {X : Over 𝐒} {P : FactorStage 𝐒 X → Prop} {s t u : FactorStage 𝐒 X}
    (h₁ : FactorChain P s t) (h₂ : FactorChain P t u) : FactorChain P s u :=
  ⟨h₁.1, h₁.2.trans h₂.2⟩

end HodgeAtoms
