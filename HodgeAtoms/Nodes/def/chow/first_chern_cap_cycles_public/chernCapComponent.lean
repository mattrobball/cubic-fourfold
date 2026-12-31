module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.section_rule
public import HodgeAtoms.Nodes.«def».chow.stacks_chow_homotopy_bridge
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.section_rule.api
import StacksFrontier.AlgebraicGeometry.Chow.GysinTrivialRestriction
public import StacksFrontier.AlgebraicGeometry.Chow.RationalEquivalence
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.LineBundle.RationalTrivialization
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.map_rationalSectionDivisor_mem_cyclesOfDimension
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
The homogeneous map uses Stacks' integral component extension. The comparison below identifies
its coefficients with the ungraded sum, using the same dense-open sections on both sides.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Topology Order

universe u

namespace HodgeAtoms.Chow

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

section Component

variable (k : Type u) [Field k] {X : Scheme.{u}} [IsLocallyNoetherian X] [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] (L : X.Modules) [SheafOfModules.isInvertible X L]


/-- The `x`-component of the cap product with `c₁(L)`: the pushforward to `X` of the divisor of a
chosen nonzero rational section of the pullback of `L` to the reduced closure `W_x` of `x`. -/
noncomputable def chernCapComponent (x : X) : AlgebraicCycle X ℤ :=
  AlgebraicCycle.map (cycleComponentι X x) height height
    (rationalSectionDivisor _
      (TauCeti.SheafOfModules.exists_dense_open_trivialization
        ((Scheme.Modules.pullback (cycleComponentι X x)).obj L)).choose_spec.2.2.some
      (TauCeti.SheafOfModules.exists_dense_open_trivialization
        ((Scheme.Modules.pullback (cycleComponentι X x)).obj L)).choose_spec.2.1)




/-- The family of components `α(x) · (i_x)_* div(s_x)` of a cycle `α` has locally finite
supports: a neighbourhood of a point meets the closure of `x` only if it contains `x`. -/
theorem locallyFinite_support_smul_chernCapComponent (α : AlgebraicCycle X ℤ) :
    LocallyFinite fun x ↦ (α x • chernCapComponent L x).support := by
  intro z
  obtain ⟨t, ht, hfin⟩ := α.supportLocallyFiniteWithinDomain z (Set.mem_univ z)
  obtain ⟨O, hOt, hO, hzO⟩ := mem_nhds_iff.mp ht
  refine ⟨O, hO.mem_nhds hzO, hfin.subset ?_⟩
  rintro x ⟨y, hy, hyO⟩
  have hy' : α x * chernCapComponent L x y ≠ 0 := by simpa using hy
  -- The `x`-component is supported on the image of `W_x`, the closure of `x`.
  have hsupp : (chernCapComponent L x).support ⊆ closure {x} := by
    refine (AlgebraicCycle.support_map_subset_range _ _ _ _).trans ?_
    change Set.range (Scheme.IdealSheafData.vanishingIdeal
      (X := X) ⟨closure {x}, isClosed_closure⟩).subschemeι ⊆ _
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
    exact subset_rfl
  have hxy : x ⤳ y := specializes_iff_mem_closure.mpr (hsupp (right_ne_zero_of_mul hy'))
  exact ⟨hOt (hxy.mem_open hO hyO), left_ne_zero_of_mul hy'⟩

/-- The cycle `Σ_x α(x) (i_x)_* div(s_x)` of a cycle `α`, a locally finite sum. -/
noncomputable def chernCapCycle (α : AlgebraicCycle X ℤ) : AlgebraicCycle X ℤ :=
  let rule : Stacks.Chow.ComponentRule (id : X → X) :=
    { cycle := chernCapComponent L
      mem_closure_of_apply_ne_zero := by
        intro x y hy
        have hsupp : (chernCapComponent L x).support ⊆ closure {x} := by
          refine (AlgebraicCycle.support_map_subset_range _ _ _ _).trans ?_
          rw [range_cycleComponentι]
        exact hsupp hy }
  rule.extend continuous_id α

/-- The coefficients of `Σ_x α(x) (i_x)_* div(s_x)` are the (finite) sums of the coefficients of
its terms. -/
theorem chernCapCycle_apply (α : AlgebraicCycle X ℤ) (y : X) :
    chernCapCycle L α y = ∑ᶠ x, α x * chernCapComponent L x y := by
  rfl

open StacksHomotopyBridge

/-- On cycles of a fixed dimension, the ungraded sum agrees with the Stacks integral
component rule using the same rational sections. -/
@[blueprint "scheme_chern_rule_by_trivialization_cap"]
theorem chernCapCycle_eq_stacks {n : ℤ} (α : cyclesOfDimension X (n + 1)) :
    chernCapCycle L α =
      ((Stacks.Chow.firstChernCapRule (Stacks.Chow.fieldChowSituation k)
        (X ↘ Spec (.of k)) n (sectionDivisorRule k L n)).extendCycleGroup
          (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq (X ↘ Spec (.of k)) (n + 1)) α)).val := by
  let C := Stacks.Chow.fieldChowSituation k
  let p := X ↘ Spec (.of k)
  let R := Stacks.Chow.firstChernCapRule C p n (sectionDivisorRule k L n)
  let β := AddEquiv.addSubgroupCongr (tauCeti_cycles_eq p (n + 1)) α
  apply Function.locallyFinsuppWithin.ext
  intro y
  rw [chernCapCycle_apply, Stacks.Chow.IntegralComponentRule.extendCycleGroup_apply,
    Stacks.Chow.ComponentRule.extend_apply]
  refine finsum_congr fun x => ?_
  change α.val x * chernCapComponent L x y = α.val x * R.toComponentRule.cycle x y
  by_cases hx : α.val x = 0
  · rw [hx, zero_mul, zero_mul]
  have hd := Stacks.Chow.schemeDeltaDimension_integralComponentAt_of_relativeDimension_eq C p x
    ((Stacks.Chow.mem_cyclesOfDimension_iff_forall_point C p (n + 1) _).mp β.property x hx)
  have hc : R.toComponentRule.cycle x = chernCapComponent L x := by
    let W := Stacks.Chow.integralComponentAt x
    have hw := Stacks.Chow.isIntegral_integralComponentAt x
    change R.totalize W = _
    rw [R.totalize_eq W hw hd]
    change AlgebraicCycle.map W.subschemeι
      (Stacks.Chow.relativeDimension C.dimensionFunction (W.subschemeι ≫ p))
      (Stacks.Chow.relativeDimension C.dimensionFunction p)
      (sectionDivisorRule k L n W hw hd).val = _
    rw [sectionDivisorRule_apply]
    unfold chernCapComponent
    rw [tauCeti_closed_pushforward_eq p (cycleComponentι X x)] <;> rfl
  rw [hc]

omit [IsLocallyNoetherian X] in
include k in
/-- The cap product with `c₁(L)` on the level of cycles, `Z_{n+1}(X) → Z_n(X)`, for the chosen
rational sections `s_x`. -/
noncomputable def cyclesChernCapCycle {n : ℤ} : cyclesOfDimension X (n + 1) →+ cyclesOfDimension X n :=
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  let p := X ↘ Spec (.of k)
  let e := fun m => AddEquiv.addSubgroupCongr (tauCeti_cycles_eq p m)
  let R := Stacks.Chow.firstChernCapRule (Stacks.Chow.fieldChowSituation k) p n
    (sectionDivisorRule k L n)
  let cap := (e n).symm.toAddMonoidHom.comp
    (R.extendCycleGroup.comp (e (n + 1)).toAddMonoidHom)
  -- Retain the chosen ungraded representative definitionally for coefficient calculations.
  cap.copy (fun α => ⟨chernCapCycle L α, by
    rw [chernCapCycle_eq_stacks k L α]
    exact (cap α).property⟩) (by
      funext α
      exact Subtype.ext (chernCapCycle_eq_stacks k L α))

omit [IsLocallyNoetherian X] in
/-- The chosen graded representative is exactly the extension of the Stacks rule. -/
theorem cyclesChernCapCycle_eq_stacks {n : ℤ} (α : cyclesOfDimension X (n + 1)) :
    AddEquiv.addSubgroupCongr (tauCeti_cycles_eq (X ↘ Spec (.of k)) n)
      (cyclesChernCapCycle k L α) =
      (Stacks.Chow.firstChernCapRule (Stacks.Chow.fieldChowSituation k)
        (X ↘ Spec (.of k)) n (sectionDivisorRule k L n)).extendCycleGroup
          (AddEquiv.addSubgroupCongr (tauCeti_cycles_eq (X ↘ Spec (.of k)) (n + 1)) α) := by
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  exact Subtype.ext (chernCapCycle_eq_stacks k L α)

end Component

end HodgeAtoms.Chow
