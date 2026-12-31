module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks
import HodgeAtoms.Nodes.«def».chern_operations_dm_stacks.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.coeff_rank_one.api
import HodgeAtoms.Nodes.«def».segre_operations_dm_stacks.api
import HodgeAtoms.Nodes.change.direct_sum_series_is_unit
import TauCeti.RingTheory.PowerSeries.Geometric.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The inverse of the total Segre series of a line is linear in the series variable. -/
@[blueprint "chern_operations_dm_stacks_rank_one"]
theorem chernOperationsDMStacks_rank_one
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsSeparatedDMFiniteType Y)
    (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = 1)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor) L]
    (e : stackFiniteLocallyFree_toEtale F ≅ L)
    (m : ℤ) (γ : rationalChowGroup Y.X m) :
    chernOperationsDMStacks Y hY F 1 hF 1 m γ = firstChernChowOperation Y hY L m γ ∧
    ∀ j : ℕ, 2 ≤ j → chernOperationsDMStacks Y hY F 1 hF j m γ = 0 := by
  let A := fun d => rationalChowGroup Y.X d
  let M := DirectSum ℤ A
  let c : Module.End ℚ M := DirectSum.toModule ℚ ℤ _ fun d =>
    (DirectSum.lof ℚ ℤ A (d - 1)).comp (firstChernChowOperation Y hY L d)
  obtain ⟨u, hu⟩ := directSum_series_isUnit_of_zero_eq_id A
    (segreOperationsDMStacks Y hY F 1 hF).2 (segreOperationsDMStacks_zero_eq_id Y hY F 1 hF)
  have hgeom : (u : PowerSeries (Module.End ℚ M)) = PowerSeries.mk (fun j => (-c) ^ j) := by
    rw [hu]
    apply PowerSeries.ext
    intro j
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    apply DirectSum.linearMap_ext
    intro d
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, DirectSum.toModule_lof]
    rw [segreOperationsDMStacks_coeff_rank_one Y hY F hF L e j d x]
    exact (firstChernChowOperationIter_total_neg_pow Y hY L j d x).symm
  have hinv : (↑u⁻¹ : PowerSeries (Module.End ℚ M)) =
      1 - PowerSeries.C (-c) * PowerSeries.X := by
    have h := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (-c)
    rw [← hgeom] at h
    calc
      (↑u⁻¹ : PowerSeries (Module.End ℚ M)) =
          ↑u⁻¹ * (↑u * (1 - PowerSeries.C (-c) * PowerSeries.X)) := by rw [h, mul_one]
      _ = _ := by rw [← mul_assoc, Units.inv_mul, one_mul]
  constructor
  · rw [chernOperationsDMStacks_coeff_of_unit Y hY F 1 hF u hu 1 m]
    simp [hinv, c, DirectSum.toModule_lof, A]
  · intro j hj
    have hj0 : j ≠ 0 := by omega
    have hj1 : j ≠ 1 := by omega
    rw [chernOperationsDMStacks_coeff_of_unit Y hY F 1 hF u hu j m]
    simp [hinv, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, PowerSeries.coeff_one, hj0, hj1]

end HodgeAtoms.Stack
