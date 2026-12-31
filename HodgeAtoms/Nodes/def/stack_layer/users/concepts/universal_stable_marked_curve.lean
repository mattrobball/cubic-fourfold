module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor

/-! # Universal stable genus-zero marked curves over a scheme -/

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- The type of universal stable genus-zero `r`-marked curves over a scheme `M` over a base
scheme `S`: an object `u` of the fibre over `M` of the stable-map slice pseudofunctor
`stableMapSlicePseudofunctor (𝟙 S) r` (a stable genus-zero `r`-marked curve over `M`), such that
every object `v` over any `S`-scheme `T` in `stableMapSlicePseudofunctor (𝟙 S) r` is isomorphic to
the restriction of `u` along a unique `S`-morphism `T ⟶ M`, and for every `S`-morphism `T ⟶ M`
there is at most one such isomorphism. -/
@[blueprint "def.stack_layer.users.concepts.universal_stable_marked_curve"]
structure universalStableMarkedCurve {S : Scheme.{u}} (M : Over S) (r : ℕ) : Type (u + 1) where
  /-- The universal stable genus-zero `r`-marked curve over `M`. -/
  family : (stableMapSlicePseudofunctor (𝟙 S) r).obj (LocallyDiscrete.mk (op M))
  /-- Each stable family has a unique classifying morphism to `M`. -/
  existsUnique_classifyingMap (T : Over S)
      (v : (stableMapSlicePseudofunctor (𝟙 S) r).obj (LocallyDiscrete.mk (op T))) :
    ∃! a : T ⟶ M,
      Nonempty
        (v ≅ ((stableMapSlicePseudofunctor (𝟙 S) r).map a.op.toLoc).toFunctor.obj family)
  /-- For each morphism to `M`, a stable family's identification with the pullback is unique. -/
  subsingleton_pullbackIso (T : Over S)
      (v : (stableMapSlicePseudofunctor (𝟙 S) r).obj (LocallyDiscrete.mk (op T))) (a : T ⟶ M) :
    Subsingleton
      (v ≅ ((stableMapSlicePseudofunctor (𝟙 S) r).map a.op.toLoc).toFunctor.obj family)

end HodgeAtoms.Stack
