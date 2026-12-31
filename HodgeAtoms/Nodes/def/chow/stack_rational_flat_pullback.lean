module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.RingTheory.Etale.StandardEtale

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The flat Chow pullback on the tensor-product presentation of rational Chow groups. -/
@[blueprint "def.chow.stack_rational_flat_pullback"]
def rationalChowFlatPullback
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n) (k : ℤ) :
    rationalChowGroup Y.X k →ₗ[ℚ] rationalChowGroup X.X (k + (n : ℤ)) :=
  let eY := (rationalChowQuotientComparison Y hY k).exists.choose
  let eX := (rationalChowQuotientComparison X hX (k + (n : ℤ))).exists.choose
  eX.toLinearMap ∘ₗ FlatPullback K hX hY g hg n hn k ∘ₗ eY.symm.toLinearMap

end HodgeAtoms.Stack
