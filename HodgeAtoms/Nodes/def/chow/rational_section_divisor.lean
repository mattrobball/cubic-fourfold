module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_public.rationalSectionDivisor

/-!
# The divisor of a nonzero rational section of an invertible module

Let `W` be an integral locally Noetherian scheme and `M` an invertible `𝒪_W`-module. A nonzero
rational section of `M` is recorded, as in TauCeti, by a rank-one trivialization
`e : 𝒪_U ≅ M|_U` on a dense open `U` (its basis section is the rational section). Its divisor
`div_M(e)` is the cycle on `W` whose coefficient at a point `x` is the order of vanishing at `x`
of `e` written in any local basis `t` of `M` near `x`: if `t = g · e` with `g` a rational function,
the coefficient is `-ord_x(g)`. This does not depend on `t`, since two local bases differ by a
regular unit near `x`. The coefficients vanish away from the points of codimension one, and they
form a locally finite family since near `x` they are those of the principal cycle `div(g⁻¹)`.

This is the cycle `div_L(s)` of [Stacks, Tag 02SJ](https://stacks.math.columbia.edu/tag/02SJ),
in the role it plays in Stacks Definition 42.25.1 (Tag 02SO). The construction follows
`Stacks.Chow.chernComponentCycle` and `Stacks.ChernCap42` in AxiomMath/Stacks, rebuilt on
TauCeti's rational trivializations (`Scheme.Modules.trivializationGeneratorRationalUnit`) and
Mathlib's orders of vanishing.

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b, StacksFrontier/AlgebraicGeometry/Chow/ChernCap42/DivisorOfSection.lean
and StacksFrontier/AlgebraicGeometry/Chow/ChernComponent/ComponentRule.lean, Apache-2.0.
Modified: restated on TauCeti's rational trivializations and Mathlib's algebraic cycles.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

variable {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W] (M : W.Modules) {U : W.Opens}
  (e : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ M.over U)
  (hU : Dense (U : Set W))


variable [SheafOfModules.isInvertible W M]



/-- The coefficient of `div_M(e)` at a point `x` is `ord_x(g⁻¹)` for any local basis `t = g · e`
of `M` defined near `x`. -/
theorem rationalSectionDivisor_apply {V : W.Opens} [Nonempty V]
    (t : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ M.over V)
    {x : W} (hx : x ∈ V) :
    rationalSectionDivisor M e hU x =
      W.ord ((trivializationGeneratorRationalUnit M e hU t)⁻¹ : W.functionFieldˣ) x :=
  (exists_ord_inv_trivializationGeneratorRationalUnit_eq M e hU x).choose_spec V t hx

end HodgeAtoms.Chow
