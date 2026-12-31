module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_gysin_global
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.iritani.borel_gysin_global.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
import HodgeAtoms.Nodes.def.iritani.borel_stage_euler
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_stage_component
import HodgeAtoms.Nodes.def.iritani.borel_stage_mul_lambda_cupwith
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_zero_surjective
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_stability

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Exactness of the global Borel Gysin sequence at ordinary cohomology: a homogeneous ordinary
class has zero Gysin boundary if and only if it is the restriction of a homogeneous Borel
class of the same degree. -/
theorem borelGlobalGysinDelExact (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (m : ℕ) (a : OrdinaryCohomologyRing Z ℂ)
    (ha : ∀ j, j ≠ m → a j = 0) :
    borelGlobalDel Z a = 0 ↔
      ∃ v : BorelCohomologyRing Z ℂ, (∀ j, j ≠ m → v j = 0) ∧
        borelGlobalRes Z v = a := by
  classical
  let A : ℕ → Type := fun j => (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)
  let O : ℕ → Type := fun j =>
    ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)
  have hhomog_of : ∀ (β : ℕ → Type) [∀ j, AddCommGroup (β j)] (d : ℕ) (x : DirectSum ℕ β),
      (∀ j, j ≠ d → x j = 0) → x = DirectSum.of β d (x d) := by
    intro β _ d x hx
    apply DirectSum.ext
    intro j
    by_cases hj : j = d
    · subst hj
      rw [DirectSum.of_eq_same]
    · rw [hx j hj, DirectSum.of_eq_of_ne (β := β) d j (x d) hj]
  rcases m with _ | k
  · constructor
    · intro _
      have ha0 : a = DirectSum.of O 0 (a 0) := hhomog_of O 0 a ha
      obtain ⟨v0, hv0⟩ := borelStageRes_zero_surjective Z (a 0)
      refine ⟨DirectSum.of A 0 v0, ?_, ?_⟩
      · intro j hj
        exact DirectSum.of_eq_of_ne (β := A) 0 j v0 hj
      · rw [borelGlobalRes_of Z 0 v0, hv0, ← ha0]
    · rintro ⟨v, hv, hres⟩
      have ha0 : a = DirectSum.of O 0 (a 0) := hhomog_of O 0 a ha
      rw [ha0, borelGlobalDel_of Z 0 (a 0)]
      simp
  · let s := k + 2
    have hnss : ¬ s ≤ k + 1 := by dsimp only [s]; omega
    have ha_of : a = DirectSum.of O (k + 1) (a (k + 1)) :=
      hhomog_of O (k + 1) a ha
    have hdel_eq : borelGlobalDel Z a =
        DirectSum.of A k
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k s (by omega))
            (borelStageDel Z s k (by omega) (a (k + 1)))) := by
      conv_lhs => rw [ha_of]
      rw [borelGlobalDel_of_succ Z k (a (k + 1))]
    have hex := (borelStageGysinExact Z s k (by dsimp only [s]; omega)
      (by dsimp only [s]; omega)).2.2
    constructor
    · intro hdel0
      have hcomp0 : (borelGlobalDel Z a) k = 0 := by rw [hdel0]; rfl
      rw [hdel_eq, DirectSum.of_eq_same] at hcomp0
      have hy0 : borelStageDel Z s k (by omega) (a (k + 1)) = 0 := by
        apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k s (by omega)).injective
        simpa using hcomp0
      obtain ⟨v_s, hv_s⟩ := (hex (a (k + 1))).mp hy0
      let e : (borelApproximation Z s).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k + 1) ≃ₗ[ℂ]
          (borelCohomology (ModuleCat.of ℂ ℂ) Z (k + 1) : Type) :=
        LinearEquiv.ofBijective
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (finiteModelInclusion Z (k + 1) s
              (Nat.le_of_lt (Nat.lt_of_not_ge hnss))) (k + 1)).hom
          (finiteBorelCohomologyStability Z (k + 1) s (k + 1)
            (Nat.le_of_lt (Nat.lt_of_not_ge hnss)) (by omega))
      let v_m : (borelCohomology (ModuleCat.of ℂ ℂ) Z (k + 1) : Type) := e v_s
      let v : BorelCohomologyRing Z ℂ := DirectSum.of A (k + 1) v_m
      have hv_hom : ∀ j, j ≠ k + 1 → v j = 0 := by
        intro j hj
        dsimp only [v]
        exact DirectSum.of_eq_of_ne (β := A) (k + 1) j v_m hj
      have hv_lift : borelStageComponent Z s (k + 1) v_m = v_s := by
        dsimp only [v_m]
        rw [borelStageComponent_of_lt hnss]
        exact e.symm_apply_apply v_s
      have hres_comp : borelStageRes Z (k + 1) (k + 1) v_m = a (k + 1) := by
        rw [← borelStageRes_stageComponent Z s (k + 1) v_m, hv_lift, hv_s]
      refine ⟨v, hv_hom, ?_⟩
      dsimp only [v]
      rw [borelGlobalRes_of Z (k + 1) v_m, hres_comp, ← ha_of]
    · rintro ⟨v, hv_hom, hres_v⟩
      have hv_of : v = DirectSum.of A (k + 1) (v (k + 1)) :=
        hhomog_of A (k + 1) v hv_hom
      have hres_v_eq : borelGlobalRes Z v =
          DirectSum.of O (k + 1)
            (borelStageRes Z (k + 1) (k + 1) (v (k + 1))) := by
        calc
          borelGlobalRes Z v =
              borelGlobalRes Z (DirectSum.of A (k + 1) (v (k + 1))) :=
            congrArg (borelGlobalRes Z) hv_of
          _ = DirectSum.of O (k + 1)
              (borelStageRes Z (k + 1) (k + 1) (v (k + 1))) := by
            dsimp only [A, O]
            exact borelGlobalRes_of Z (k + 1) (v (k + 1))
      have hres_comp : borelStageRes Z (k + 1) (k + 1) (v (k + 1)) = a (k + 1) := by
        have h1 : DirectSum.of O (k + 1)
              (borelStageRes Z (k + 1) (k + 1) (v (k + 1))) = a :=
          hres_v_eq.symm.trans hres_v
        have h2 : DirectSum.of O (k + 1)
              (borelStageRes Z (k + 1) (k + 1) (v (k + 1))) =
            DirectSum.of O (k + 1) (a (k + 1)) :=
          h1.trans ha_of
        exact DirectSum.of_injective (β := O) (k + 1) h2
      let v_s : (borelApproximation Z s).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k + 1) :=
        borelStageComponent Z s (k + 1) (v (k + 1))
      have hv_res : borelStageRes Z s (k + 1) v_s = a (k + 1) := by
        dsimp only [v_s]
        rw [borelStageRes_stageComponent Z s (k + 1) (v (k + 1)), hres_comp]
      have hdel_zero : borelStageDel Z s k (by omega) (a (k + 1)) = 0 :=
        (hex (a (k + 1))).mpr ⟨v_s, hv_res⟩
      rw [hdel_eq, hdel_zero]
      simp

end HodgeAtoms
