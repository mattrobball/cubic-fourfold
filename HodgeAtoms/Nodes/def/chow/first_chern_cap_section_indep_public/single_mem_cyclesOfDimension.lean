module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles

/-!
# The cap product with `c₁(L)` does not depend on the chosen rational sections

For a point `x` of dimension `n + 1` of a scheme `X` locally of finite type over a field, with
reduced closure `i : W → X`, the cap product `c₁(L) ∩ [W]` is the class of `i_* div(s)` for every
nonzero rational section `s` of `i^* L`: two such sections have divisors differing by a principal
cycle `div(f)` on `W`, whose pushforward is rationally equivalent to zero
([Stacks, Definition 42.25.1 (Tag 02SO)](https://stacks.math.columbia.edu/tag/02SO) and the
remark that the class is independent of the section).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b, StacksFrontier/AlgebraicGeometry/Chow/InvertibleChernSpecialization.lean
(`Stacks.Chow.firstChernClassCapOfInvertible_integral`) and
StacksFrontier/AlgebraicGeometry/Chow/DivisorOfInvertibleSheaf.lean, Apache-2.0. Modified: restated
on TauCeti's Chow groups over a field.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Order

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] (L : X.Modules) [SheafOfModules.isInvertible X L]

omit [IsLocallyNoetherian X] in
open Classical in
/-- The cycle `[W]` of the reduced closure of a point `x` of dimension `m`, the cycle with
coefficient one at `x` and zero elsewhere, is an `m`-cycle. -/
theorem single_mem_cyclesOfDimension {m : ℤ} {x : X} (hx : x ∈ pointsOfDimension X m) :
    Function.locallyFinsuppWithin.single x (1 : ℤ) ∈ cyclesOfDimension X m := by
  rw [mem_cyclesOfDimension_iff]
  intro y hy
  rw [Function.mem_support, Function.locallyFinsuppWithin.single_apply] at hy
  split_ifs at hy with h
  · exact h ▸ hx
  · exact absurd rfl hy


end HodgeAtoms.Chow
