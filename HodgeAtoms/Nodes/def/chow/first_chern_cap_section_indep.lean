module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.rational_section_divisor_mul
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.cyclesChernCap
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension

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


open Classical in
/-- **Independence of the rational section** (Stacks 02SO). Let `x` be a point of dimension
`n + 1` of `X`, `i : W → X` its reduced closure and `s` any nonzero rational section of `i^* L`
(a rank-one trivialization `e` of `i^* L` on a dense open). Then `c₁(L) ∩ [W]` is the class of
`i_* div(s)` in `CH_n(X)`; in particular this class does not depend on `s`. -/
@[blueprint "def.chow.first_chern_cap_section_indep"]
theorem cyclesChernCap_eq_of_section {n : ℤ} {x : X} (hx : x ∈ pointsOfDimension X (n + 1))
    {U : (cycleComponent X x).Opens}
    (e : _root_.SheafOfModules.free (R := (cycleComponent X x).ringCatSheaf.over U) PUnit ≅
      ((Scheme.Modules.pullback (cycleComponentι X x)).obj L).over U)
    (hU : Dense (U : Set (cycleComponent X x))) :
    cyclesChernCap k L ⟨Function.locallyFinsuppWithin.single x 1,
        single_mem_cyclesOfDimension hx⟩ =
      cycleClass ⟨AlgebraicCycle.map (cycleComponentι X x) height height
          (rationalSectionDivisor _ e hU),
        map_rationalSectionDivisor_mem_cyclesOfDimension k L hx e hU⟩ := by
  -- On the cycle `[W]` the locally finite sum has the single term `(i_x)_* div(s_x)`.
  have hsingle : chernCapCycle L (Function.locallyFinsuppWithin.single x 1) =
      chernCapComponent L x := by
    ext y
    rw [chernCapCycle_apply, finsum_eq_single _ x fun x' hx' ↦ by
      simp [Function.locallyFinsuppWithin.single_apply, hx']]
    simp [Function.locallyFinsuppWithin.single_apply]
  obtain ⟨f, hf⟩ := rationalSectionDivisor_eq_add_div _
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X x)).obj L)).choose_spec.2.2.some
    (TauCeti.SheafOfModules.exists_dense_open_trivialization
      ((Scheme.Modules.pullback (cycleComponentι X x)).obj L)).choose_spec.2.1 e hU
  refine cycleClass_eq_cycleClass_iff.mpr (mem_ratEquiv_of_coe_eq_map_div (cycleComponentι X x)
    (genericPoint_cycleComponent_mem_pointsOfDimension hx) f⁻¹ ?_)
  rw [AddSubgroup.coe_sub]
  change chernCapCycle L _ - AlgebraicCycle.map (cycleComponentι X x) height height
    (rationalSectionDivisor _ e hU) = _
  rw [hsingle]
  unfold chernCapComponent
  rw [hf]
  ext y
  by_cases hy : y ∈ Set.range (cycleComponentι X x)
  · obtain ⟨w, rfl⟩ := hy
    simp only [Function.locallyFinsuppWithin.coe_sub, Function.locallyFinsuppWithin.coe_add,
      Pi.sub_apply, Pi.add_apply, AlgebraicCycle.map_height_apply_of_isClosedImmersion,
      AlgebraicCycle.div_apply, Units.val_inv_eq_inv_val, Scheme.ord_inv]
    ring
  · simp [AlgebraicCycle.map_apply_eq_zero_of_notMem_range _ _ _ _ hy]

end HodgeAtoms.Chow
