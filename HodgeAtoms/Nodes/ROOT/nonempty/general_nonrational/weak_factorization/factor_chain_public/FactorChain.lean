module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.step
public import Mathlib.Logic.Relation

@[expose] public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A finite chain of elementary steps from stage `s` to stage `t`, all of whose stages satisfy
`P`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.factor_chain"]
def FactorChain {X : Over 𝐒} (P : FactorStage 𝐒 X → Prop)
    (s t : FactorStage 𝐒 X) : Prop :=
  P s ∧ Relation.ReflTransGen
    (fun a b => (∃ f : a.obj.left.PartialIso b.obj.left, IsFactorStep a b f) ∧ P b) s t


end HodgeAtoms
