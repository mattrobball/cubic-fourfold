module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.stack_top_is_closed_substack

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

universe u

/-- Equality of the pushed-forward whole-stack fundamental cycles gives equality of their
rational Chow classes. -/
theorem closedSubstackFundamentalChow_pushforward_of_cycle_eq {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y) (he : IsProperMorphismDMStacks hX hY e)
    (k : ℤ)
    (hcycle : cyclePushforward hX hY e he k
        ((closedSubstackFundamentalCycle_existsUnique X hX
          ((top_isClosedSubstack X.X).choose) k).exists.choose) =
      (closedSubstackFundamentalCycle_existsUnique Y hY
        ((top_isClosedSubstack Y.X).choose) k).exists.choose) :
    chowProperPushforward K k hX hY e he
        (closedSubstackFundamentalChowClass X hX ((top_isClosedSubstack X.X).choose) k) =
      closedSubstackFundamentalChowClass Y hY ((top_isClosedSubstack Y.X).choose) k := by
  have hClass :
      chowProperPushforward K k hX hY e he
          (closedSubstackFundamentalChowClass X hX ((top_isClosedSubstack X.X).choose) k) =
        closedSubstackFundamentalChowClass Y hY ((top_isClosedSubstack Y.X).choose) k := by
    let αX := (closedSubstackFundamentalCycle_existsUnique X hX
      ((top_isClosedSubstack X.X).choose) k).exists.choose
    let αY := (closedSubstackFundamentalCycle_existsUnique Y hY
      ((top_isClosedSubstack Y.X).choose) k).exists.choose
    let R := rationalEquivalenceSubspace K X hX k
    let S := rationalEquivalenceSubspace K Y hY k
    let pCyc := cyclePushforward hX hY e he k
    have hdescends : R ≤ S.comap pCyc := by
      dsimp [R, S, pCyc]
      rw [rationalEquivalenceSubspace_eq]
      apply Submodule.span_le.mpr
      rintro _ ⟨W, hW, ν, f, rfl⟩
      exact principal_divisor_pushforward hX hY e he k W hW ν f
    let eX := (rationalChowQuotientComparison X hX k).exists.choose
    let eY := (rationalChowQuotientComparison Y hY k).exists.choose
    change eY.toLinearMap
        ((R.mapQ S pCyc hdescends)
          (eX.symm.toLinearMap (eX.toLinearMap (Submodule.Quotient.mk αX)))) =
      eY.toLinearMap (Submodule.Quotient.mk αY)
    have hcancel :
        eX.symm.toLinearMap (eX.toLinearMap (Submodule.Quotient.mk αX)) =
          Submodule.Quotient.mk αX := by
      exact eX.symm_apply_apply _
    have hmap :
        (R.mapQ S pCyc hdescends) (Submodule.Quotient.mk αX) =
          Submodule.Quotient.mk (pCyc αX) := by
      exact Submodule.mapQ_apply R S pCyc αX
    rw [hcancel, hmap]
    exact congrArg (fun z => eY.toLinearMap (Submodule.Quotient.mk z)) hcycle
  exact hClass

end HodgeAtoms.Stack
