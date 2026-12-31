module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_cycles_scheme
public import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_stack_chow_proper_pushforward.scheme_stack_cycle_pushforward_tensor
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import TauCeti.AlgebraicGeometry.ResidueDegree
import Mathlib.RingTheory.RingHom.EssFiniteType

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

/-- Proper pushforward between representable stacks of projective schemes sends the cycle of a
point to the residue degree times the cycle of the image point, when the dimension is kept. -/
theorem schemePointCycle_pushforward (U V : Over S)
    [AlgebraicGeometry.IsIntegral U.left] [IsLocallyNoetherian U.left] [IsProjective U.hom]
    [AlgebraicGeometry.IsIntegral V.left] [IsLocallyNoetherian V.left] [IsProjective V.hom]
    (p : V ⟶ U) [IsProper p.left] (q : StackOver.Hom Rep(V) Rep(U))
    (hq : q.left = schemeStackMap p.left)
    (hqp : IsProperMorphismDMStacks (schemeStackOver_dm_ft V) (schemeStackOver_dm_ft U) q)
    (d : ℕ) (x : V.left) (hpx : p.left x ∈ Chow.pointsOfDimension U.left (d : ℤ))
    (β : rationalCycleGroupDMStack Rep(V) (schemeStackOver_dm_ft V).1
      (schemeStackOver_dm_ft V).2.1 (schemeStackOver_dm_ft V).2.2 (d : ℤ))
    (hβ : PointCycle(V, d, x, β))
    (β' : rationalCycleGroupDMStack Rep(U) (schemeStackOver_dm_ft U).1
      (schemeStackOver_dm_ft U).2.1 (schemeStackOver_dm_ft U).2.2 (d : ℤ))
    (hβ' : PointCycle(U, d, p.left x, β')) :
    p.left.residueDegree x ≠ 0 ∧
      cyclePushforward (schemeStackOver_dm_ft V) (schemeStackOver_dm_ft U) q hqp (d : ℤ) β =
        (p.left.residueDegree x : ℚ) • β' := by
  obtain ⟨hx, hcx⟩ := hβ
  obtain ⟨hpx', hcpx⟩ := hβ'
  let : V.left.Over S := ⟨V.hom⟩
  let : U.left.Over S := ⟨U.hom⟩
  have : LocallyOfFiniteType (V.left ↘ S) := inferInstanceAs (LocallyOfFiniteType V.hom)
  have : LocallyOfFiniteType (U.left ↘ S) := inferInstanceAs (LocallyOfFiniteType U.hom)
  have : p.left.IsOver S := ⟨Over.w p⟩
  have hres : p.left.residueDegree x ≠ 0 := by
    have hnm : Order.height (p.left x) = Order.height x := by
      obtain ⟨n, hn, hnd⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp hx
      obtain ⟨m, hm, hmd⟩ := TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mp hpx
      have : n = m := by omega
      rw [hm, hn, this]
    rw [Scheme.Hom.residueDegree_ne_zero_iff]
    letI : Algebra (U.left.residueField (p.left x)) (V.left.residueField x) :=
      (p.left.residueFieldMap x).hom.toAlgebra
    have : IsScalarTower ℂ (U.left.residueField (p.left x)) (V.left.residueField x) :=
      IsScalarTower.of_algebraMap_eq fun c ↦ (p.left.residueFieldMap_algebraMap ℂ x c).symm
    change Module.Finite (U.left.residueField (p.left x)) (V.left.residueField x)
    have : Algebra.EssFiniteType (U.left.residueField (p.left x)) (V.left.residueField x) :=
      RingHom.essFiniteType_algebraMap.mp
        (RingHom.EssFiniteType.residueFieldMap (LocallyOfFiniteType.stalkMap p.left x))
    have h1 := trdeg_add_eq ℂ (U.left.residueField (p.left x)) (A := V.left.residueField x)
    have hV := TauCeti.AlgebraicGeometry.trdeg_residueField_lt_aleph0 ℂ x
    have hU := TauCeti.AlgebraicGeometry.trdeg_residueField_lt_aleph0 ℂ (p.left x)
    rw [TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField ℂ (p.left x),
      TauCeti.AlgebraicGeometry.height_eq_toNat_trdeg_residueField ℂ x] at hnm
    have h0 : Algebra.trdeg (U.left.residueField (p.left x)) (V.left.residueField x) = 0 := by
      have hlt : Algebra.trdeg (U.left.residueField (p.left x)) (V.left.residueField x) <
          Cardinal.aleph0 := lt_of_le_of_lt (h1 ▸ le_add_self) hV
      have h2 := congrArg Cardinal.toNat h1
      rw [Cardinal.toNat_add hU hlt] at h2
      have h4 : (Algebra.trdeg ℂ (U.left.residueField (p.left x))).toNat =
          (Algebra.trdeg ℂ (V.left.residueField x)).toNat := by exact_mod_cast hnm
      have h3 : (Algebra.trdeg (U.left.residueField (p.left x))
          (V.left.residueField x)).toNat = 0 := by omega
      exact (Cardinal.toNat_eq_zero.mp h3).resolve_right (not_le.mpr hlt)
    have : Algebra.IsAlgebraic (U.left.residueField (p.left x)) (V.left.residueField x) :=
      trdeg_eq_zero_iff.mp h0
    exact Algebra.finite_of_essFiniteType_of_isAlgebraic
  refine ⟨hres, ?_⟩
  have key := schemeStack_cyclePushforward_tensor ℂ V U p (d : ℤ)
    (schemeStackOver_dm_ft V) (schemeStackOver_dm_ft U) q hq hqp β
  have hmap : Chow.cyclesMap ℂ p.left (n := (d : ℤ))
        ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hx⟩ =
      (p.left.residueDegree x : ℤ) •
        ⟨Function.locallyFinsuppWithin.single (p.left x) (1 : ℤ),
          HodgeAtoms.Chow.single_mem_cyclesOfDimension hpx'⟩ := by
    refine Subtype.ext ?_
    rw [TauCeti.AlgebraicGeometry.Chow.coe_cyclesMap, AddSubgroup.coe_zsmul,
      AlgebraicCycle.map_height_single ℂ]
    ext y
    change _ = (p.left.residueDegree x : ℤ) • (Function.locallyFinsuppWithin.single (p.left x) (1 : ℤ) y)
    simp only [Function.locallyFinsuppWithin.single_apply, one_mul]
    split <;> simp
  set cU := (exists_addEquiv_cyclesOfDimension_schemeStack U.left (d : ℤ)).choose with hcU
  set bU := (rationalCycleBasisComparison Rep(U) (schemeStackOver_dm_ft U) (d : ℤ)).choose
    with hbU
  have hinj : Function.Injective
      (fun z => LinearMap.lTensor ℚ cU.toAddMonoidHom.toIntLinearMap (bU z)) :=
    (LinearEquiv.lTensor ℚ cU.toIntLinearEquiv).injective.comp bU.injective
  apply hinj
  change LinearMap.lTensor ℚ cU.toAddMonoidHom.toIntLinearMap (bU _) =
    LinearMap.lTensor ℚ cU.toAddMonoidHom.toIntLinearMap (bU _)
  rw [key, hcx, map_smul bU, map_rat_smul, hcpx, LinearMap.lTensor_tmul]
  change (1 : ℚ) ⊗ₜ[ℤ] (Chow.cyclesMap ℂ p.left _) = _
  rw [hmap, TensorProduct.tmul_smul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]

end HodgeAtoms.Stack
