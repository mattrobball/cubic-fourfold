module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.RationalTrivialization
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Sheaves.Abelian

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



omit [IsLocallyNoetherian X] in
/-- The reduced closure of a point of dimension `m` has its generic point of dimension `m`. -/
theorem genericPoint_cycleComponent_mem_pointsOfDimension {m : ℤ} {x : X}
    (hx : x ∈ pointsOfDimension X m) :
    genericPoint (cycleComponent X x) ∈ pointsOfDimension (cycleComponent X x) m := by
  -- The closed immersion sends the generic point to `x` and preserves heights.
  have hgen : cycleComponentι X x (genericPoint (cycleComponent X x)) = x :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton x
  rw [mem_pointsOfDimension, ← Scheme.Hom.height_apply_eq_height (cycleComponentι X x), hgen]
  exact mem_pointsOfDimension.mp hx








end Component

end HodgeAtoms.Chow
