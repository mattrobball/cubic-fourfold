module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_dimension
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.RationalTrivialization
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension
public import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_public.rationalSectionDivisor

/-!
# The first Chern class of an invertible module capped with cycles

Let `k` be a field, `X` a scheme locally of finite type over `k` and `L` an invertible
`𝒪_X`-module. For a point `x` of `X` let `i_x : W_x → X` be the reduced closed subscheme on the
closure of `x` (HodgeConjecture's `cycleComponent X x`), an integral scheme. Choose a nonzero
rational section `s_x` of `i_x^* L` (a rank-one trivialization of `i_x^* L` on a dense open). The
cap product of [Stacks, Definition 42.25.1 (Tag 02SO)](https://stacks.math.columbia.edu/tag/02SO)
is

  `c₁(L) ∩ - : Z_{n+1}(X) → CH_n(X)`,  `Σ_x a_x [W_x] ↦ class of Σ_x a_x (i_x)_* div(s_x)`,

the sum being locally finite. The class does not depend on the chosen sections
(`def.chow.first_chern_cap_section_indep`).

Proof adapted from AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit
c496df0d9beea9deaeabcea8492605f9a0a2313b, StacksFrontier/AlgebraicGeometry/Chow/ChernComponent/ClassRule.lean
(`Stacks.Chow.firstChernClassCapOfInvertible`), StacksFrontier/AlgebraicGeometry/Chow/FirstChernClass.lean
and StacksFrontier/AlgebraicGeometry/Chow/InvertibleChernSpecialization.lean, Apache-2.0.
Modified: restated on TauCeti's Chow groups over a field, with integral closed subschemes indexed
by their generic points.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Order

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

section Component

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] (L : X.Modules) [SheafOfModules.isInvertible X L]





include k in
/-- For a point `x` of dimension `n + 1`, the pushforward to `X` of the divisor of any nonzero
rational section of `L` pulled back to the reduced closure of `x` is an `n`-cycle. -/
theorem map_rationalSectionDivisor_mem_cyclesOfDimension {n : ℤ} {x : X}
    (hx : x ∈ pointsOfDimension X (n + 1)) {U : (cycleComponent X x).Opens}
    (e : _root_.SheafOfModules.free (R := (cycleComponent X x).ringCatSheaf.over U) PUnit ≅
      ((Scheme.Modules.pullback (cycleComponentι X x)).obj L).over U)
    (hU : Dense (U : Set (cycleComponent X x))) :
    AlgebraicCycle.map (cycleComponentι X x) height height (rationalSectionDivisor _ e hU) ∈
      cyclesOfDimension X n := by
  let : (cycleComponent X x).Over (Spec (.of k)) := ⟨cycleComponentι X x ≫ X ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType (cycleComponent X x ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (cycleComponentι X x ≫ X ↘ Spec (.of k)))
  have h := (cyclesPushforward (cycleComponentι X x)
    ⟨_, rationalSectionDivisor_mem_cyclesOfDimension k _ e hU
      (genericPoint_cycleComponent_mem_pointsOfDimension hx)⟩).2
  rwa [coe_cyclesPushforward] at h






end Component

end HodgeAtoms.Chow
