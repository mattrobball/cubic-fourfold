module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Casting a pushed normalized section divisor along a degree equality: the cast of
the degree-`d` proper pushforward of `firstChernNormalizedDivisor ... d` to degree
`e` is the degree-`e` proper pushforward of `firstChernNormalizedDivisor ... e`. -/
@[blueprint "cast_cyclePushforward_normalizedDivisor"]
theorem cast_cyclePushforward_firstChernNormalizedDivisor
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (W : IntegralClosedSubstack X) (hWDM : IsDeligneMumford W.W.toStack)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F)
    (hs : s ≠ zeroRationalSection W.W.toStack F)
    (a : normalizationDatum X W)
    (f : a.source.toOver ⟶ Y.toOver)
    (hf : IsProperMorphismDMStacks
      ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated,
        a.sourceWhole.isFiniteType⟩ hY f)
    {d e : ℤ} (h : d = e) :
    cast (congrArg (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2) h)
      (cyclePushforward
        ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated,
          a.sourceWhole.isFiniteType⟩ hY f hf d
        (firstChernNormalizedDivisor X W hWDM F hF s hs a d)) =
      cyclePushforward
        ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated,
          a.sourceWhole.isFiniteType⟩ hY f hf e
        (firstChernNormalizedDivisor X W hWDM F hF s hs a e) := by
  cases h; rfl

end HodgeAtoms.Stack
