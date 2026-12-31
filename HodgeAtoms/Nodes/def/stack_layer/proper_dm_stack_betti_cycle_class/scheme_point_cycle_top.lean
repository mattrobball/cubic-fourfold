module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft

import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.scheme_point_cycle_span
import TauCeti.AlgebraicGeometry.Chow.Basic

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped TensorProduct Classical

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" U ")" => (⟨schemeStack (Over.left U), schemeStackMap (Over.hom U)⟩ : StackOver S)
set_option quotPrecheck false in
local notation3 "PointCycle(" U ", " d ", " x ", " β ")" =>
  (∃ hx : x ∈ Chow.pointsOfDimension (Over.left U) ((d : ℕ) : ℤ),
    LinearMap.lTensor ℚ (exists_addEquiv_cyclesOfDimension_schemeStack (Over.left U)
          ((d : ℕ) : ℤ)).choose.toAddMonoidHom.toIntLinearMap
        ((rationalCycleBasisComparison Rep(U) (schemeStackOver_dm_ft U) ((d : ℕ) : ℤ)).choose β) =
      (1 : ℚ) ⊗ₜ[ℤ] ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩)

/-- On an integral projective complex scheme of dimension `e`, the `d`-cycles vanish when
`e < d`, and are multiples of the fundamental cycle when `e = d`. -/
theorem schemePointCycle_top (U : Over S)
    [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left] [IsProjective U.hom]
    (d e : ℕ) (he : genericPoint U.left ∈ Chow.pointsOfDimension U.left (e : ℤ))
    (β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
      (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ)) :
    (e < d → β = 0) ∧
      (e = d → ∀ β0 : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
        (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ),
          PointCycle(U, d, genericPoint U.left, β0) → ∃ r : ℚ, β = r • β0) := by
  have hle : ∀ x : U.left, x ≤ genericPoint U.left := fun x =>
    genericPoint_specializes x
  obtain ⟨n, hn, hne⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp he
  have hβ : β ∈ Submodule.span ℚ
      {β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
        (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ) |
        ∃ x : U.left, PointCycle(U, d, x, β)} := by
    rw [schemePointCycle_span U d]
    trivial
  refine ⟨fun hed => ?_, fun hed β0 h0 => ?_⟩
  · refine (Submodule.mem_bot ℚ).mp (Submodule.span_le.mpr ?_ hβ)
    rintro β' ⟨x, hx, -⟩
    obtain ⟨m, hm, hmd⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp hx
    have h := Order.height_mono (hle x)
    rw [hm, hn, Nat.cast_le] at h
    omega
  · have key : Submodule.span ℚ
        {β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
          (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ) |
          ∃ x : U.left, PointCycle(U, d, x, β)} ≤ Submodule.span ℚ {β0} := by
      refine Submodule.span_mono ?_
      rintro β' ⟨x, hβ'⟩
      obtain ⟨hx, hcx⟩ := id hβ'
      obtain ⟨m, hm, hmd⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp hx
      have hxg : x = genericPoint U.left := by
        by_contra hne'
        have hlt : x < genericPoint U.left := by
          refine lt_of_le_not_ge (hle x) fun h => hne' ?_
          exact ((genericPoint_specializes x).antisymm h).eq.symm
        have h := Order.height_strictMono hlt (by rw [hm]; exact ENat.natCast_lt_top m)
        rw [hm, hn, Nat.cast_lt] at h
        omega
      subst hxg
      obtain ⟨_, h0c⟩ := h0
      refine Set.mem_singleton_iff.mpr ?_
      apply (rationalCycleBasisComparison Rep(U) (schemeStackOver_dm_ft U) (d : ℤ)).choose.injective
      apply (LinearEquiv.lTensor ℚ (exists_addEquiv_cyclesOfDimension_schemeStack U.left
        (d : ℤ)).choose.toIntLinearEquiv).injective
      exact hcx.trans h0c.symm
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (key hβ)
    exact ⟨r, hr.symm⟩

end HodgeAtoms.Stack
