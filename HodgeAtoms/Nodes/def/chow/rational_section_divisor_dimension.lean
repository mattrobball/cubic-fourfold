module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_public.rationalSectionDivisor

/-!
# The divisor of a rational section has dimension one less

On an integral scheme `W` locally of finite type over a field whose generic point has dimension
`n + 1`, the divisor `div_M(e)` of a nonzero rational section of an invertible module is an
`n`-cycle: it is supported on points of codimension one, and by the dimension formula these have
dimension `n` ([Stacks, Tag 02SJ](https://stacks.math.columbia.edu/tag/02SJ),
which places `div_L(s)` in `Z_{n-1}(X)` for `dim X = n`).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b, StacksFrontier/AlgebraicGeometry/Chow/ChernComponent/ComponentRule.lean
(`Stacks.Chow.chernComponentCycle`), Apache-2.0. Modified: the delta-dimension is replaced by
TauCeti's height grading over a field, using TauCeti's dimension formula.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {W : Scheme.{u}} [IsIntegral W] [IsLocallyNoetherian W]
  [W.Over (Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))]
  (M : W.Modules) [SheafOfModules.isInvertible W M] {U : W.Opens}
  (e : _root_.SheafOfModules.free (R := W.ringCatSheaf.over U) PUnit ≅ M.over U)
  (hU : Dense (U : Set W))

include k in
/-- **The divisor of a rational section is a cycle of one dimension less.** On an integral scheme
locally of finite type over a field `k`, whose generic point has dimension `n + 1`, the divisor
`div_M(e)` of a nonzero rational section of an invertible module lies in `Z_n(W)`. -/
@[blueprint "def.chow.rational_section_divisor_dimension"]
theorem rationalSectionDivisor_mem_cyclesOfDimension {n : ℤ}
    (hW : genericPoint W ∈ pointsOfDimension W (n + 1)) :
    rationalSectionDivisor M e hU ∈ cyclesOfDimension W n := by
  rw [mem_cyclesOfDimension_iff]
  intro x hx
  obtain ⟨V, t, hxV⟩ := Scheme.Modules.exists_mem_trivialization M x
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  rw [Function.mem_support, rationalSectionDivisor_apply M e hU t hxV] at hx
  -- Only points of codimension one carry a nonzero order.
  have hx1 : coheight x = 1 := by
    by_contra h
    exact hx (W.ord_eq_zero_of_coheight_neq_one h _)
  -- The generic point has codimension zero, so `dim W = n + 1`.
  obtain ⟨m, hm, hmn⟩ := mem_pointsOfDimension.mp hW
  have hgen := coheight_add_height_eq_topologicalKrullDim k (genericPoint W)
  have hc0 : coheight (genericPoint W) = 0 :=
    coheight_eq_zero.mpr (Scheme.isMax_iff_eq_genericPoint.mpr rfl)
  rw [hc0, hm] at hgen
  have hx' := coheight_add_height_eq_topologicalKrullDim k x
  rw [hx1, ← hgen] at hx'
  have hfin : height x ≠ ⊤ := by
    intro h
    rw [h] at hx'
    simp at hx'
    exact ENat.top_ne_natCast m (WithBot.coe_injective (by rw [WithBot.coe_natCast]; exact hx'))
  lift height x to ℕ using hfin with d hd
  refine mem_pointsOfDimension.mpr ⟨d, hd.symm, ?_⟩
  have h : ((1 + d : ℕ) : WithBot ℕ∞) = ((0 + m : ℕ) : WithBot ℕ∞) := by
    push_cast
    exact_mod_cast hx'
  have h' : 1 + d = 0 + m := by exact_mod_cast h
  omega

end HodgeAtoms.Chow
