module

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain_public.FactorChain
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain_public.FactorChain

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A stage satisfying the predicate admits the empty chain. -/
theorem FactorChain.refl {X : Over 𝐒} {P : FactorStage 𝐒 X → Prop}
    {s : FactorStage 𝐒 X} (hs : P s) : FactorChain P s s :=
  ⟨hs, Relation.ReflTransGen.refl⟩

/-- Append an elementary step whose target satisfies the stage predicate. -/
theorem FactorChain.tail {X : Over 𝐒} {P : FactorStage 𝐒 X → Prop}
    {s t u : FactorStage 𝐒 X} (h : FactorChain P s t)
    {f : t.obj.left.PartialIso u.obj.left} (hf : IsFactorStep t u f) (hu : P u) :
    FactorChain P s u :=
  ⟨h.1, h.2.tail ⟨⟨f, hf⟩, hu⟩⟩

/-- Tail induction on the elementary steps of a factor chain, retaining the predicate at
both stages of every step. -/
theorem FactorChain.inductionOn {X : Over 𝐒} {P motive : FactorStage 𝐒 X → Prop}
    {s t : FactorStage 𝐒 X} (h : FactorChain P s t) (base : P s → motive s)
    (step : ∀ {a b : FactorStage 𝐒 X}, P a → P b →
      ∀ (f : a.obj.left.PartialIso b.obj.left), IsFactorStep a b f → motive a → motive b) :
    motive t := by
  have hMotive : motive t ∧ P t := by
    obtain ⟨hs, path⟩ := h
    induction path with
    | refl => exact ⟨base hs, hs⟩
    | tail _ hedge ih =>
        obtain ⟨⟨f, hf⟩, hb⟩ := hedge
        exact ⟨step ih.2 hb f hf ih.1, hb⟩
  exact hMotive.1

end HodgeAtoms
