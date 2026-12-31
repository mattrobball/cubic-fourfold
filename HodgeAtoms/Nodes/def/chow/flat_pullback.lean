module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.flat_pullback_ratequiv

/-!
# Flat pullback on Chow groups

Let `k` be a field and `f : X ⟶ Y` a flat morphism over `k` of pure relative dimension `r` between
schemes locally of finite type over `k`. Since the flat pullback of cycles
`TauCeti.AlgebraicGeometry.Chow.cyclesPullback k f r` sends cycles rationally equivalent to zero to cycles
rationally equivalent to zero (Stacks 02S1, `def.chow.flat_pullback_ratequiv`), it descends to the
flat pullback `f^* : CH_n(Y) →+ CH_{n+r}(X)` of Chow groups
([Stacks, Section 42.20](https://stacks.math.columbia.edu/tag/02S1); Fulton, *Intersection
Theory*, Theorem 1.7).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/FlatPullback/GeneralRationalEquivalence.lean
(`Stacks.Chow.flatPullbackChowOfRelativeDimension`), Apache-2.0. Modified: restated on Tau Ceti's
Chow carrier over a field, as a lift of `TauCeti.AlgebraicGeometry.Chow.cyclesPullback`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow.ChowGroup

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- **Flat pullback on Chow groups.** For a flat morphism `f : X ⟶ Y` over a field `k` of pure
relative dimension `r`, between schemes locally of finite type over `k`, the map
`f^* : CH_n(Y) →+ CH_{n+r}(X)` induced by the flat pullback of `n`-cycles
`TauCeti.AlgebraicGeometry.Chow.cyclesPullback k f r`. -/
@[blueprint "def.chow.flat_pullback"]
noncomputable def flatPullback (f : X ⟶ Y) [f.IsOver (Spec (.of k))] [Flat f] (r : ℕ)
    [PureRelativeDimension r f] {n : ℤ} : ChowGroup Y n →+ ChowGroup X (n + r) :=
  TauCeti.AlgebraicGeometry.Chow.ChowGroup.lift (cycleClass.comp (cyclesPullback k f r))
    fun _ hα ↦ cycleClass_eq_zero_iff.mpr (cyclesFlatPullback_mem_ratEquiv k f r hα)



end HodgeAtoms.Chow.ChowGroup
