module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

/-- The slice clauses of the stable-map virtual-class specification, as a predicate on a
comparison square: for a smooth connected projective complex variety `Y` of relative dimension
`d`, a marking number `n`, a degree `β`, and a rational Chow degree family `z` on
`M = M_{0,n}(Y, β)`, this is the predicate on maps `p : M → B` and `q : C → B` that
[`IsVirtualFundamentalClassOnSlice`] states for `z`, the 2-fibre-product projections of `p` and
`q`, and the universal stable-map target-lift predicate. -/
@[blueprint "stable_map_slice_clauses"]
def StableMapSliceClauses
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (z : RationalChowDegreeFamily (stableMapDMRealization Y n β).X) :
    ∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B →
      StackInGroupoids.Hom C B → Prop :=
  fun {B C} p q =>
    IsVirtualFundamentalClassOnSlice Y d n β (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q)
      (fun h F => IsUniversalStableMapTargetAbsoluteLift Y n β p q h F) z

end HodgeAtoms.Stack
