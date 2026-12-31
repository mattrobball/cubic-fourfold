module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.marked_map_degree_locus
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor

/-! # Genus-zero stable maps of a given homology class over a complex scheme -/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

noncomputable section

/-- For a scheme `Y` over `ℂ`, `n ≥ 0` and a class `β` in `H₂(Y(ℂ), ℤ)`, an `n`-pointed
genus-zero stable map of class `β` over a `ℂ`-scheme `S`: a genus-zero `n`-marked map over `S`
to `Y` (a proper flat family of connected nodal curves of arithmetic genus zero with `n` sections
through the relative smooth locus and an `S`-morphism to `Y`), which is stable, and whose fibres
at all complex points of `S` have homology class `β`. -/
@[blueprint "def.stack_layer.users.concepts.genus_zero_stable_map"]
structure GenusZeroStableMap
    (Y : Over (Spec (.of ℂ))) (n : ℕ)
    (beta : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (AlgebraicGeometry.ComplexPoint Y))
    (S : Over (Spec (.of ℂ)))
    [_hS : LocallyOfFiniteType S.hom] where
  /-- The underlying genus-zero `n`-marked stable map over `S` to `Y`. -/
  toStableMap : (stableMapSlicePseudofunctor Y.hom n).obj (LocallyDiscrete.mk (op S))
  /-- At every complex point of `S` the fibre has homology class `beta`. -/
  fiber_class : markedMapDegreeLocus Y.left Y.hom n S _hS toStableMap.obj beta = Set.univ

end

end HodgeAtoms.Stack
