module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace.api
public import Mathlib.RingTheory.Etale.StandardEtale
public import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Proper pushforward transported to the tensor-product presentation of rational Chow groups. -/
@[blueprint "def.chow.stack_rational_pushforward"]
def chowProperPushforward
    (K : Type u) [Field K] (k : ℤ)
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p) :
    rationalChowGroup X.X k →ₗ[ℚ] rationalChowGroup Y.X k :=
  let R := rationalEquivalenceSubspace K X hX k
  let S := rationalEquivalenceSubspace K Y hY k
  let pCyc := cyclePushforward hX hY p hp k
  have descends : R ≤ S.comap pCyc := by
    dsimp only [R]
    rw [rationalEquivalenceSubspace_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨W, hW, ν, f, rfl⟩
    exact principal_divisor_pushforward hX hY p hp k W hW ν f
  let eX := (rationalChowQuotientComparison X hX k).exists.choose
  let eY := (rationalChowQuotientComparison Y hY k).exists.choose
  eY.toLinearMap.comp ((R.mapQ S pCyc descends).comp eX.symm.toLinearMap)

end HodgeAtoms.Stack
