module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.RationalTrivialization
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.chernCapComponent
import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge.api
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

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

/-- **The first Chern class of an invertible module capped with cycles** (Stacks 02SO). For a
scheme `X` locally of finite type over a field `k` and an invertible `𝒪_X`-module `L`, the map
`c₁(L) ∩ - : Z_{n+1}(X) → CH_n(X)` sending `Σ_x a_x [W_x]` to the class of the locally finite sum
`Σ_x a_x (i_x)_* div(s_x)`, where `i_x : W_x → X` is the reduced closure of the point `x` and
`s_x` a chosen nonzero rational section of `i_x^* L`. -/
@[blueprint "def.chow.first_chern_cap_cycles"]
noncomputable def cyclesChernCap {n : ℤ} : cyclesOfDimension X (n + 1) →+ ChowGroup X n :=
  cycleClass.comp (cyclesChernCapCycle k L)

open StacksHomotopyBridge

/-- On every cycle the cap class is Stacks' first Chern class cap under the comparison. -/
theorem tauCeti_chowEquiv_cyclesChernCap {n : ℤ} (α : cyclesOfDimension X (n + 1)) :
    tauCeti_chowEquiv (X ↘ Spec (.of k)) n (cyclesChernCap k L α) =
      Stacks.Chow.firstChernClassCap (Stacks.Chow.fieldChowSituation k)
        (X ↘ Spec (.of k)) n (sectionDivisorRule k L n)
        (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq (X ↘ Spec (.of k)) (n + 1)) α) := by
  rw [cyclesChernCap, AddMonoidHom.comp_apply, tauCeti_chowEquiv_mk,
    cyclesChernCapCycle_eq_stacks]
  rfl

end Component

end HodgeAtoms.Chow
