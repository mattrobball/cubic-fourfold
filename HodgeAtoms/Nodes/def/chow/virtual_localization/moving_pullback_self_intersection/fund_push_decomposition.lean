module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_cycle_exists_unique
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.fundamental_class_single

/-!
# Pushing the fundamental class of a closed substack

The proper pushforward of the fundamental class of a closed substack of a Deligne–Mumford stack
equals the sum of the pushforwards of the fundamental classes of its maximal integral substacks,
with the same coefficients as in the fundamental cycle. The decomposition is linear over the
fundamental cycle, so this is independent of the chosen maximal substack witnesses.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The proper pushforward of the fundamental class of a closed substack is the sum of the
pushforwards of the fundamental classes of its maximal integral substacks, with the same
coefficients as the fundamental cycle. -/
theorem chowProperPushforward_closedSubstackFundamentalChowClass {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (hfp : IsProperMorphismDMStacks hX hY f)
    (F : ClosedSubstack X.X) (a : ℤ) :
    chowProperPushforward K a hX hY f hfp
        (closedSubstackFundamentalChowClass X hX F a) =
      (closedSubstackFundamentalCycle_existsUnique X hX F a).exists.choose.sum
        (fun Z q => q • chowProperPushforward K a hX hY f hfp
          (closedSubstackFundamentalChowClass X hX Z.1.W a)) := by
  classical
  let c := (closedSubstackFundamentalCycle_existsUnique X hX F a).exists.choose
  change chowProperPushforward K a hX hY f hfp
    ((rationalChowQuotientComparison X hX a).exists.choose (Submodule.Quotient.mk c)) =
    c.sum _
  clear_value c
  induction c using Finsupp.induction_linear with
  | zero => rw [Submodule.Quotient.mk_zero, map_zero, map_zero, Finsupp.sum_zero_index]
  | add c d hc hd =>
    rw [Submodule.Quotient.mk_add, map_add, map_add, hc, hd,
      Finsupp.sum_add_index (by intros; exact zero_smul _ _) (by intros; exact add_smul _ _ _)]
  | single Z q =>
    rw [Finsupp.sum_single_index (by exact zero_smul _ _),
      closedSubstackFundamentalChowClass_eq_quotient_single hX Z.1 a Z.2,
      ← Finsupp.smul_single_one Z q, Submodule.Quotient.mk_smul, map_smul, map_smul]

end HodgeAtoms.Stack
