module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.support_in_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.image_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If the reduced image `V` of `W` in `Y` does not have dimension `k + 1`, proper pushforward to
`Y` kills the cycle of a principal divisor from the normalization of `W`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image"]
theorem principal_divisor_pushforward_of_image_dim_ne {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (k : ℤ) (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W) (r : (substackFunctionField X W)ˣ)
    (V : IntegralClosedSubstack Y)
    (hWs : IsDeligneMumford (W.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (hVs : IsDeligneMumford (V.W.toStackOver Y).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver Y) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver Y))
    (factor : StackOver.Hom (W.W.toStackOver X) (V.W.toStackOver Y))
    (hfactor : IsProperMorphismDMStacks hWs hVs factor)
    (hcomm : Nonempty (((show W.W.toStack.toSchPseudofunctor ⟶ V.W.toStack.toSchPseudofunctor from
          factor.left) ≫
          (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            (V.W.inclusionOver Y).left)) ≅
        (show W.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (W.W.inclusionOver X).left) ≫
          (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left)))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField,
              (factor.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (hVdim : V.dimension ≠ if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥) :
    cyclePushforward hX hY p hp k
      (cyclePushforward
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
        hX (show ν.source.toOver ⟶ X.toOver from
          ν.nu ≫ ClosedSubstack.inclusionOver X W.W)
        (normalization_pushforward_proper X W ν) k
        (principalDivisor K X k W hW ν r)) = 0 := by
  classical
  let hN : IsDeligneMumford ν.source.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack ν.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ν.source :=
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
  let iν : StackOver.Hom ν.source X := (show ν.source.toOver ⟶ X.toOver from
    ν.nu ≫ ClosedSubstack.inclusionOver X W.W)
  have hiν : IsProperMorphismDMStacks hN hX iν := normalization_pushforward_proper X W ν
  have hq : IsProperMorphismDMStacks hN hY (show ν.source.toOver ⟶ Y.toOver from iν ≫ p) :=
    dmStackProperComposition hN hX hY iν p hiν hp
  have hcomp := (properCyclePushforwardFunctoriality ν.source hN k).2 X Y hX hY iν p hiν hp hq
  change (cyclePushforward hX hY p hp k).comp (cyclePushforward hN hX iν hiν k)
    (principalDivisor K X k W hW ν r) = 0
  rw [← hcomp]
  ext t
  by_cases ht : t.1 = V
  · obtain ⟨T, hT⟩ := t
    subst ht
    exact pushforward_principalDivisor_coeff_image_eq_zero hX hY p hp k W hW ν T hWs hVs factor
      hfactor hcomm hdense hq r hT
  · exact pushforward_normalization_coeff_eq_zero_of_ne_image hX hY p hp k W hW ν V hWs hVs
      factor hfactor hcomm hdense hq hVdim _ t ht

end HodgeAtoms.Stack
