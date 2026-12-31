module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.finite_cover_push_surjective
public import Mathlib.Basic.Complex.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "B" => Spec (CommRingCat.of ℂ)
local notation "schemeOverAsStack" Z =>
  StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

open IntegralSubstack

/-- A finite surjective scheme cover has a source cycle generator whose proper pushforward is a
nonzero rational multiple of any fixed target cycle generator. -/
@[blueprint "finite_cover_cycle_generator_lift"]
theorem finiteCover_cycleGeneratorLift (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Z : Over B) (p : StackOver.Hom (schemeOverAsStack Z) X)
    (hcover : IsFiniteSurjectiveSchemeCoverDMStack X Z p)
    (hZ : IsDeligneMumford (schemeOverAsStack Z).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (schemeOverAsStack Z) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (schemeOverAsStack Z))
    (hp : IsProperMorphismDMStacks hZ hX p) (k : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) :
    ∃ (D : {D : IntegralClosedSubstack (schemeOverAsStack Z) //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) (c : ℚ),
      c ≠ 0 ∧
        cyclePushforward hZ hX p hp k (Finsupp.single D (1 : ℚ)) =
          c • Finsupp.single W (1 : ℚ) :=
  finiteSurjectiveCover_generatorLift hX Z p hcover hZ hp k W

end HodgeAtoms.Stack
