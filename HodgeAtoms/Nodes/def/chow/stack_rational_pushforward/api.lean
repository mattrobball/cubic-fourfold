module

public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import all HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends_public.cyclePushforward_preservesRationalEquivalence

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward takes the Chow class of a rational cycle to the class of
its pushforward cycle. -/
theorem chowProperPushforward_cycleClass {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) (k : ℤ)
    (α : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 k) :
    chowProperPushforward K k hX hY p hp
        ((rationalChowQuotientComparison X hX k).exists.choose (Submodule.Quotient.mk α)) =
      (rationalChowQuotientComparison Y hY k).exists.choose
        (Submodule.Quotient.mk (cyclePushforward hX hY p hp k α)) := by
  let R := rationalEquivalenceSubspace K X hX k
  let S := rationalEquivalenceSubspace K Y hY k
  let g := cyclePushforward hX hY p hp k
  have hg : R ≤ S.comap g := Submodule.map_le_iff_le_comap.mp
    (cyclePushforward_preservesRationalEquivalence K k hX hY p hp)
  let e := (rationalChowQuotientComparison X hX k).exists.choose
  let d := (rationalChowQuotientComparison Y hY k).exists.choose
  change d ((R.mapQ S g hg) (e.symm (e (Submodule.Quotient.mk α)))) =
    d (Submodule.Quotient.mk (g α))
  rw [e.symm_apply_apply]
  exact congrArg d (Submodule.mapQ_apply R S g α)

end HodgeAtoms.Stack
