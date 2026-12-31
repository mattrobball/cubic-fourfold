module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation_total
import all HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.qrr_twisting_operation_total
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_chern_character_total_commute
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.zariski_etale_module_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The twisting operation `c_0` is the identity. -/
@[blueprint "qrr_twisting_operation_total_zero"]
theorem qrrTwistingOperationTotal_zero {Y : SmoothProjectiveComplexVariety} (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf Y.scheme) :
    qrrTwistingOperationTotal n β W hW V 0 = 1 := by
  unfold qrrTwistingOperationTotal
  dsimp only
  set ch : W × ℕ →
      Module.End ℚ (DirectSum ℤ fun m => rationalChowGroup (stableMapDMRealization Y n β).X m) :=
    fun p => stableMapIndexChernCharacterTotal n β
      ((normalChartEtaleModule Y.scheme).obj (V p.1).obj)
      (HodgeAtoms.SchemeEtaleZariski.zariskiEtaleModule_isFiniteLocallyFree Y.scheme (V p.1)) p.2 with hch
  have hA : IsMulCommutative (Algebra.adjoin ℚ (Set.range ch)) := by
    apply Algebra.isMulCommutative_adjoin
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact stableMapIndexChernCharacterTotal_commute _ _ _ _ a.2 b.2
  let _ : CommRing (Algebra.adjoin ℚ (Set.range ch)) :=
    { Algebra.semiringToRing ℚ with mul_comm := hA.is_comm.comm }
  have hfactor_gen : ∀ {R : Type 1} [CommRing R] [Algebra ℚ R] (f : ℕ → R), f 0 = 0 →
      PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst (PowerSeries.mk f)) = 1 := by
    intro R _ _ f hf
    have h0 : PowerSeries.constantCoeff (PowerSeries.mk f) = 0 := by
      rw [PowerSeries.constantCoeff_mk]
      exact hf
    have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero h0 (PowerSeries.exp ℚ)
    rw [PowerSeries.constantCoeff_exp, map_one] at h
    exact h
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [map_prod]
  refine congrArg Subtype.val (a₂ := (1 : Algebra.adjoin ℚ (Set.range ch))) ?_
  apply Finset.prod_eq_one
  intro x _
  apply hfactor_gen
  exact ite_eq_left rfl

end HodgeAtoms.Stack
