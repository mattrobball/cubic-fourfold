module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding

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

/-- Two local bases `t₁`, `t₂` of an invertible module near a point `x`, read against a rational
trivialization `e`, have the same order of vanishing at `x`: they differ by a regular unit on the
overlap of their domains. -/
theorem ord_trivializationGeneratorRationalUnit_eq {V₁ V₂ : W.Opens} [Nonempty V₁] [Nonempty V₂]
    (t₁ : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V₁) PUnit ≅ M.over V₁)
    (t₂ : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V₂) PUnit ≅ M.over V₂)
    {x : W} (hx₁ : x ∈ V₁) (hx₂ : x ∈ V₂) :
    W.ord (trivializationGeneratorRationalUnit M e hU t₁ : W.functionField) x =
      W.ord (trivializationGeneratorRationalUnit M e hU t₂ : W.functionField) x := by
  have : Nonempty (V₁ ⊓ V₂ : W.Opens) := ⟨⟨x, hx₁, hx₂⟩⟩
  obtain ⟨r, hr⟩ := exists_rationalFunction_trivializationGenerator_eq_mul M e hU t₁ t₂
    (homOfLE inf_le_left) (homOfLE inf_le_right)
  rw [rationalFunction_map, rationalFunction_map, ← coe_trivializationGeneratorRationalUnit,
    ← coe_trivializationGeneratorRationalUnit] at hr
  have hr0 : W.germToFunctionField (V₁ ⊓ V₂) (r : Γ(W, V₁ ⊓ V₂)) ≠ 0 :=
    (r.isUnit.map (W.germToFunctionField (V₁ ⊓ V₂)).hom).ne_zero
  rw [hr, Scheme.ord_mul hr0 (Units.ne_zero _), Scheme.ord_of_isUnit r.isUnit ⟨hx₁, hx₂⟩,
    zero_add]





end HodgeAtoms.Chow
