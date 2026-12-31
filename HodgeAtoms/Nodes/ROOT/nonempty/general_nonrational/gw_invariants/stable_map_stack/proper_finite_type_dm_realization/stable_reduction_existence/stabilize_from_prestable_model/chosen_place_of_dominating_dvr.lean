module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.Dvr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.stabilize_from_prestable_model.dedekind_local_overring_at_center

public section

namespace HodgeAtoms.Stack

/-- A DVR dominating the base in a finite separable extension of its fraction field gives a
chosen place of the normalization, with the given DVR as its localization. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.stabilize_from_prestable_model.chosen_place_of_dominating_dvr"]
theorem chosen_place_of_dominating_dvr
    (R K L V : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [Algebra R L] [IsScalarTower R K L]
    [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Algebra R V] [IsLocalHom (algebraMap R V)]
    [Algebra V L] [IsFractionRing V L] [IsScalarTower R V L] :
    ∃ (P : Ideal (integralClosure R L)) (hP : P.IsMaximal)
      (_ : P.LiesOver (IsLocalRing.maximalIdeal R)) (i : Algebra (integralClosure R L) V),
      letI := hP
      letI := i
      IsLocalization.AtPrime V P ∧
        IsScalarTower R (integralClosure R L) V ∧ IsScalarTower (integralClosure R L) V L := by
  let C := integralClosure R L
  let j := IsScalarTower.toAlgHom R V L
  let e := AlgEquiv.ofInjective j (IsFractionRing.injective V L)
  have le_range : C ≤ j.range := by
    intro x hx
    exact IsIntegrallyClosed.algebraMap_eq_of_integral (R := V)
      ((show IsIntegral R x from hx).tower_top)
  let f : C →ₐ[R] V := e.symm.toAlgHom.comp (Subalgebra.inclusion le_range)
  let : Algebra C V := f.toRingHom.toAlgebra
  have : IsScalarTower R C V := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  have : IsScalarTower C V L := IsScalarTower.of_algebraMap_eq fun c => by
    exact (congrArg Subtype.val (e.apply_symm_apply (Subalgebra.inclusion le_range c))).symm
  let P := (IsLocalRing.maximalIdeal V).under C
  have : P.LiesOver (IsLocalRing.maximalIdeal R) := ⟨by
    dsimp only [P]
    rw [Ideal.under_under]
    exact (IsLocalRing.maximalIdeal_comap (algebraMap R V)).symm⟩
  have : IsFractionRing C L := IsIntegralClosure.isFractionRing_of_finite_extension R K L C
  have : IsDedekindDomain C := integralClosure.isDedekindDomain R K L
  have : FaithfulSMul R L := FaithfulSMul.trans R K L
  have : FaithfulSMul R C := FaithfulSMul.tower_bot R C L
  have hP : P ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (IsDiscreteValuationRing.not_a_field R) P
  have : P.IsMaximal := .of_liesOver_isMaximal P (IsLocalRing.maximalIdeal R)
  exact ⟨P, inferInstance, inferInstance, inferInstance, dedekind_local_overring_at_center C V L hP,
    inferInstance, inferInstance⟩

end HodgeAtoms.Stack
