module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
/-- Sum the normalized divisor orders with the ranks of the full fibres of
their reduced supports. The normalized principal divisor has integer coefficients. -/
@[blueprint "stack_normalization_fiber_coefficient"]
noncomputable def normalizationFiberCoefficient {K F : Type u} [Field K] [Field F]
    (X : StackOver (Spec (CommRingCat.of K))) (k : ℤ) (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W) (f : (substackFunctionField X W)ˣ)
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X) : ℤ :=
  let p : ν.source.toOver ⟶ X.toOver := ν.nu ≫ ClosedSubstack.inclusionOver X W.W
  let z := principalDivisor K X k W hW ν f
  ∑ D ∈ z.support, (finitePointFiberDegree
    ((ClosedSubstack.inclusionOver ν.source D.1.W).left.vcomp p.left) r : ℤ) * (z D).num

end HodgeAtoms.Stack
