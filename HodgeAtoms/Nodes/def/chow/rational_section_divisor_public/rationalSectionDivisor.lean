module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_private.helpers_0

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

/-- At every point `x` there is an integer equal to `ord_x(g⁻¹)` for every local basis `t = g · e`
of `M` defined near `x`: local bases exist, and any two give the same order. -/
theorem exists_ord_inv_trivializationGeneratorRationalUnit_eq (x : W) :
    ∃ n : ℤ, ∀ (V : W.Opens) [Nonempty V]
      (t : _root_.SheafOfModules.free (R := W.ringCatSheaf.over V) PUnit ≅ M.over V), x ∈ V →
        n = W.ord ((trivializationGeneratorRationalUnit M e hU t)⁻¹ : W.functionFieldˣ) x := by
  obtain ⟨V₀, t₀, hx₀⟩ := exists_mem_trivialization M x
  have : Nonempty V₀ := ⟨⟨x, hx₀⟩⟩
  refine ⟨W.ord ((trivializationGeneratorRationalUnit M e hU t₀)⁻¹ : W.functionFieldˣ) x,
    fun V _ t hx ↦ ?_⟩
  rw [Units.val_inv_eq_inv_val, Scheme.ord_inv, Units.val_inv_eq_inv_val, Scheme.ord_inv,
    ord_trivializationGeneratorRationalUnit_eq M e hU t₀ t hx₀ hx]

/-- **The divisor of a nonzero rational section of an invertible module** on an integral locally
Noetherian scheme `W`: for a rank-one trivialization `e` of `M` on a dense open `U`, the cycle
`div_M(e) = Σ_x ord_x(e) [x]`, where `ord_x(e) = ord_x(g⁻¹)` if a local basis `t` of `M` near `x`
equals `g · e` (Stacks 02SJ); this does not depend on `t`
(`rationalSectionDivisor_apply`). -/
@[blueprint "def.chow.rational_section_divisor"]
noncomputable def rationalSectionDivisor : AlgebraicCycle W ℤ where
  toFun x := (exists_ord_inv_trivializationGeneratorRationalUnit_eq M e hU x).choose
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' z _ := by
    obtain ⟨V, t, hzV⟩ := exists_mem_trivialization M z
    have : Nonempty V := ⟨⟨z, hzV⟩⟩
    obtain ⟨s, hs, hfin⟩ := Scheme.exists_mem_nhds_finite_inter_support_ord
      (trivializationGeneratorRationalUnit M e hU t)⁻¹ z
    refine ⟨s ∩ V, Filter.inter_mem hs (V.isOpen.mem_nhds hzV), hfin.subset ?_⟩
    rintro x ⟨⟨hxs, hxV⟩, hx⟩
    refine ⟨hxs, ?_⟩
    simp only [Function.mem_support] at hx ⊢
    rwa [(exists_ord_inv_trivializationGeneratorRationalUnit_eq M e hU x).choose_spec V t hxV]
      at hx


end HodgeAtoms.Chow
