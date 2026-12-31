module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

/-- A degree twice the rank class on the matching stage represents the negative
parameter power if its homogeneous inclusion is the corresponding projective power. -/
theorem borel_neg_lambda_pow_of_stage
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (n : ℕ) (a : borelStageFamily Y (2 * n + 2) (2 * n + 2))
    (ha : DirectSum.of (borelStageFamily Y (2 * n + 2)) (2 * n + 2) a =
      (-DirectSum.of (borelStageFamily Y (2 * n + 2)) 2
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
          (TopCat.ofHom (finiteModelProjectiveProjection Y (2 * n + 2))) 2).hom
            (weightOneChernClass (2 * n + 2)))) ^ (n + 1)) :
    DirectSum.of (borelRingFamily Y) (2 * n + 2) a = (-borelLambda Y ℂ) ^ (n + 1) := by
  have hp (m : ℕ) : ∃ b : borelRingFamily Y (2 * m + 2),
      (-borelLambda Y ℂ) ^ (m + 1) = DirectSum.of (borelRingFamily Y) (2 * m + 2) b := by
    obtain ⟨c, hc⟩ := borelLambda_degree_two Y ℂ
    have hn : -borelLambda Y ℂ = DirectSum.of (borelRingFamily Y) 2 (-c) :=
      (congrArg Neg.neg hc).trans (map_neg _ _).symm
    induction m with
    | zero => exact ⟨-c, (pow_one _).trans hn⟩
    | succ m ih =>
      obtain ⟨b, hb⟩ := ih
      rw [pow_succ _ (m + 1), hb, hn, DirectSum.of_mul_of]
      exact ⟨_, rfl⟩
  have hpow (m : ℕ) :
      borelStageRestriction Y (2 * n + 2) ((-borelLambda Y ℂ) ^ (m + 1)) =
        (-borelStageRestriction Y (2 * n + 2) (borelLambda Y ℂ)) ^ (m + 1) := by
    induction m with
    | zero => rw [pow_one, pow_one, map_neg]
    | succ m ih =>
      rw [pow_succ _ (m + 1), borelStageRestriction_mul, ih, map_neg, pow_succ _ (m + 1)]
  obtain ⟨b, hb⟩ := hp n
  have he := hpow n
  rw [borelStageRestriction_borelLambda, ← ha, hb,
    ← DirectSum.lof_eq_of ℂ ℕ (borelRingFamily Y) _ b,
    borelStageRestriction_of, borelStageComponent_of_le le_rfl,
    finiteModelInclusion_self, TopCat.singularCohomologyMap_id, DirectSum.lof_eq_of] at he
  have hba : b = a := DirectSum.of_injective (β := borelStageFamily Y (2 * n + 2)) (2 * n + 2) he
  rw [hb, hba]

end HodgeAtoms
