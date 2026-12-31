module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle

/-!
# The cycle of a closed subscheme: transitivity

For closed immersions `a : A ⟶ B` and `b : B ⟶ C` of locally Noetherian schemes, the cycle
`[A]_m` read in `C` is the pushforward along `b` of `[A]_m` read in `B`.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b,
StacksFrontier/AlgebraicGeometry/Chow/FlatPullback/ClosedImmersionBaseChange.lean
(`Stacks.Chow.closedSubschemeCycleCoeff_comp_isClosedImmersion`), Apache-2.0. Modified: restated on TauCeti's
Chow carrier.
-/

@[expose] public section

open AlgebraicGeometry Order CategoryTheory TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- **Transitivity of the cycle of a closed subscheme.** For closed immersions `a : A ⟶ B` and
`b : B ⟶ C` into locally Noetherian schemes, `[A]_m` read in `C` through `a ≫ b` is the pushforward
along `b` of `[A]_m` read in `B` through `a`. -/
@[blueprint "def.chow.closed_subscheme_cycle_comp"]
theorem closedSubschemeCycle_comp {A B C : Scheme.{u}} [IsLocallyNoetherian B]
    [IsLocallyNoetherian C] (a : A ⟶ B) [IsClosedImmersion a] (b : B ⟶ C) [IsClosedImmersion b]
    (m : ℤ) :
    closedSubschemeCycle (a ≫ b) m = cyclesPushforward b (closedSubschemeCycle a m) := by
  apply Subtype.ext
  simp only [closedSubschemeCycle, coe_cyclesPushforward]
  exact AlgebraicCycle.map_height_comp_of_isClosedImmersion a b _


end HodgeAtoms.Chow
