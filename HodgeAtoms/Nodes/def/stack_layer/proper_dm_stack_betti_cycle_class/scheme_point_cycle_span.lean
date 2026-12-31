module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft

import TauCeti.AlgebraicGeometry.Chow.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower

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

/-- The rational cycles of the representable stack of a projective complex scheme are spanned by
the cycles of its points. -/
theorem schemePointCycle_span (U : Over S)
    [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left] [IsProjective U.hom]
    (d : ℕ) :
    Submodule.span ℚ {β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
      (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ) |
        ∃ x : U.left, PointCycle(U, d, x, β)} = ⊤ := by
  have : CompactSpace U.left := (quasiCompact_iff_compactSpace U.hom).mp inferInstance
  set cU := (exists_addEquiv_cyclesOfDimension_schemeStack U.left (d : ℤ)).choose with hcU
  set bU := (rationalCycleBasisComparison Rep(U) (schemeStackOver_dm_ft U) (d : ℤ)).choose
    with hbU
  let E := bU.trans (LinearEquiv.baseChange ℤ ℚ _ _ cU.toIntLinearEquiv)
  let t : {x : U.left // x ∈ Chow.pointsOfDimension U.left (d : ℤ)} →
      ℚ ⊗[ℤ] Chow.cyclesOfDimension U.left (d : ℤ) :=
    fun x => (1 : ℚ) ⊗ₜ[ℤ] ⟨Function.locallyFinsuppWithin.single x.1 (1 : ℤ),
      HodgeAtoms.Chow.single_mem_cyclesOfDimension x.2⟩
  have ht : Submodule.span ℚ (Set.range t) = ⊤ := by
    rw [eq_top_iff]
    rintro v -
    induction v using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | add v w hv hw => exact Submodule.add_mem _ hv hw
    | tmul r α =>
      have hfin : (Function.support (α : AlgebraicCycle U.left ℤ)).Finite :=
        Function.locallyFinsupp.finite_support _
      have hmem : ∀ x ∈ hfin.toFinset, x ∈ Chow.pointsOfDimension U.left (d : ℤ) := by
        intro x hx
        by_contra h
        exact (hfin.mem_toFinset.mp hx)
          (TauCeti.AlgebraicGeometry.Chow.apply_eq_zero_of_notMem_pointsOfDimension α.2 h)
      let m : hfin.toFinset → Chow.cyclesOfDimension U.left (d : ℤ) := fun x =>
        ⟨Function.locallyFinsuppWithin.single x.1 (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension (hmem x.1 x.2)⟩
      have hα : α = ∑ x ∈ hfin.toFinset.attach, (α : AlgebraicCycle U.left ℤ) x.1 • m x := by
        refine Subtype.ext ?_
        ext y
        let ev : Chow.cyclesOfDimension U.left (d : ℤ) →+ ℤ :=
          { toFun := fun a => (a : AlgebraicCycle U.left ℤ) y
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
        change ev α = ev (∑ x ∈ hfin.toFinset.attach, (α : AlgebraicCycle U.left ℤ) x.1 • m x)
        have hm : ∀ x : hfin.toFinset, ev (m x) = if y = x.1 then 1 else 0 := fun x => by
          change Function.locallyFinsuppWithin.single x.1 (1 : ℤ) y = _
          exact Function.locallyFinsuppWithin.single_apply
        rw [map_sum]
        simp only [map_zsmul, hm, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_attach hfin.toFinset
          (fun x => if y = x then (α : AlgebraicCycle U.left ℤ) x else 0), Finset.sum_ite_eq]
        split_ifs with hy
        · rfl
        · exact of_not_not fun h => hy (hfin.mem_toFinset.mpr h)
      have hr : r ⊗ₜ[ℤ] α = ∑ x ∈ hfin.toFinset.attach,
          (r * ((α : AlgebraicCycle U.left ℤ) x.1 : ℚ)) • t ⟨x.1, hmem x.1 x.2⟩ := by
        conv_lhs => rw [hα]
        rw [TensorProduct.tmul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        change _ = (r * ((α : AlgebraicCycle U.left ℤ) x.1 : ℚ)) • ((1 : ℚ) ⊗ₜ[ℤ] m x)
        rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', zsmul_eq_mul, smul_eq_mul,
          mul_one, mul_comm]
      rw [hr]
      exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  rw [eq_top_iff]
  rintro β -
  have h1 : E β ∈ Submodule.span ℚ (Set.range t) := by
    rw [ht]
    trivial
  have h2 : Submodule.span ℚ (Set.range t) ≤ (Submodule.span ℚ
      {β : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
        (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ) |
        ∃ x : U.left, PointCycle(U, d, x, β)}).comap E.symm.toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    refine Submodule.subset_span ⟨x.1, x.2, ?_⟩
    change E (E.symm (t x)) = t x
    exact E.apply_symm_apply _
  have h3 := h2 h1
  rw [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, E.symm_apply_apply] at h3
  exact h3

end HodgeAtoms.Stack
