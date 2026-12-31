module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_finite_support
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_cycle_group_dm_stack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The degree-`d` divisor cycle of a nonzero rational section on the normalization source,
with coefficients given by its integer orders viewed in `ℚ`. -/
@[blueprint "def.first_chern_operation_dm_stacks.section_divisor"]
def sectionDivisor
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (Y : StackOver B) (W : IntegralClosedSubstack Y)
    (a : normalizationDatum Y W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf
      a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (d : ℤ) :
    rationalCycleGroupDMStack a.source a.sourceWhole.isDeligneMumford
      a.sourceWhole.isSeparated a.sourceWhole.isFiniteType d := by
  refine Finsupp.ofSupportFinite (fun D => (sectionOrder Y W a M s hs D.val : ℚ)) ?_
  refine (Set.Finite.preimage (f := Subtype.val) (fun _ _ _ _ h => Subtype.ext h)
    (sectionOrder_finite_support Y W a M s hs)).subset ?_
  intro D hD
  change sectionOrder Y W a M s hs D.val ≠ 0
  intro hZero
  exact hD (by simp [hZero])

end HodgeAtoms.Stack.IntegralSubstack
