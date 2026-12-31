module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The Chern operation `c_j(F)` as an endomorphism of the total rational Chow group
`CH_*(Y)_ℚ = ⨁_m CH_m(Y)_ℚ`: on the summand `CH_m(Y)_ℚ` it is `c_j(F)` followed by the inclusion
of `CH_{m - j}(Y)_ℚ`. -/
@[blueprint "chern_operation_total"]
def chernOperationTotal
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (r : ℕ)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = r)
    (j : ℕ) :
    Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup Y.X m) :=
  DirectSum.toModule ℚ ℤ _ fun m =>
    (DirectSum.lof ℚ ℤ (fun d => rationalChowGroup Y.X d) (m - (j : ℤ))).comp
      (chernOperationsDMStacks Y hY F r hF j m)

end HodgeAtoms.Stack
