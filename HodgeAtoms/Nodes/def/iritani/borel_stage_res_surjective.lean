module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers
import HodgeAtoms.Nodes.def.iritani.borel_global_gysin_del_exact
import HodgeAtoms.Nodes.def.iritani.borel_global_gysin_lam_exact
import HodgeAtoms.Nodes.def.iritani.borel_gysin_global.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_zero_surjective

public section

namespace HodgeAtoms

/-- Regularity of the parameter kills the Gysin boundary, so every ordinary
class lifts in its own degree at the stable stage. -/
theorem borelStageRes_surjective_of_lambda_injective (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (hinj : Function.Injective (fun v : BorelCohomologyRing Z ℂ => borelLambda Z ℂ * v))
    (m : ℕ) : Function.Surjective (borelStageRes Z m m) := by
  cases m with
  | zero => exact borelStageRes_zero_surjective Z
  | succ k =>
    intro x
    let A := fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)
    let O := fun j : ℕ =>
      ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)
    let a := DirectSum.of O (k + 1) x
    have ha : ∀ j, j ≠ k + 1 → a j = 0 :=
      fun j hj => DirectSum.of_eq_of_ne (β := O) (k + 1) j x hj
    have hd : ∀ j, j ≠ k → (borelGlobalDel Z a) j = 0 := by
      intro j hj
      dsimp only [a]
      rw [borelGlobalDel_of_succ]
      exact DirectSum.of_eq_of_ne (β := A) k j _ hj
    have hz : borelGlobalDel Z a = 0 := by
      apply hinj
      change borelLambda Z ℂ * borelGlobalDel Z a = borelLambda Z ℂ * 0
      rw [mul_zero]
      exact (borelGlobalGysinLamExact Z k _ hd).mpr ⟨a, ha, rfl⟩
    obtain ⟨v, hv, he⟩ := (borelGlobalGysinDelExact Z (k + 1) a ha).mp hz
    have hve : v = DirectSum.of A (k + 1) (v (k + 1)) := by
      apply DirectSum.ext
      intro j
      by_cases hj : j = k + 1
      · subst j
        rw [DirectSum.of_eq_same]
      rw [hv j hj, DirectSum.of_eq_of_ne (β := A) (k + 1) j _ hj]
    refine ⟨v (k + 1), DirectSum.of_injective (β := O) (k + 1) ?_⟩
    rw [← borelGlobalRes_of Z (k + 1) (v (k + 1)), ← hve]
    exact he

end HodgeAtoms
