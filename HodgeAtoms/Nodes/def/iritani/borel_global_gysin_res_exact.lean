module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_gysin_global
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.iritani.borel_gysin_global.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_euler
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_stage_component
import HodgeAtoms.Nodes.def.iritani.borel_stage_mul_lambda_cupwith
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_stability

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Exactness of the global Borel Gysin sequence at the Borel cohomology ring: in each degree
the kernel of restriction to the fibre is the image of multiplication by the equivariant
parameter `λ`. -/
theorem borelGlobalGysinResExact (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (k : ℕ) (u : BorelCohomologyRing Z ℂ)
    (hu : ∀ j, j ≠ k + 2 → u j = 0) :
    borelGlobalRes Z u = 0 ↔
      ∃ v : BorelCohomologyRing Z ℂ, (∀ j, j ≠ k → v j = 0) ∧
        borelLambda Z ℂ * v = u := by
  classical
  let A : ℕ → Type := fun j => (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)
  let O : ℕ → Type := fun j =>
    ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)
  let s := k + 4
  let lamB : (borelApproximation Z s).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (finiteModelProjectiveProjection Z s)) 2).hom (weightOneChernClass s)
  have hks2 : k + 2 < s := by dsimp only [s]; omega
  have hnsk : ¬ s ≤ k := by dsimp only [s]; omega
  have hnsk2 : ¬ s ≤ k + 2 := by dsimp only [s]; omega
  have hof_neg : ∀ (β : ℕ → Type) [∀ j, AddCommGroup (β j)] (i : ℕ) (a : β i),
      -(DirectSum.of β i a) = DirectSum.of β i (-a) := by
    intro β _ i a
    apply DirectSum.ext
    intro j
    by_cases hj : j = i
    · subst hj
      simp
    · simp [DirectSum.of_eq_of_ne (β := β) i j a hj]
  have hhomog_of : ∀ (β : ℕ → Type) [∀ j, AddCommGroup (β j)] (d : ℕ) (x : DirectSum ℕ β),
      (∀ j, j ≠ d → x j = 0) → x = DirectSum.of β d (x d) := by
    intro β _ d x hx
    apply DirectSum.ext
    intro j
    by_cases hj : j = d
    · subst hj
      rw [DirectSum.of_eq_same]
    · rw [hx j hj, DirectSum.of_eq_of_ne (β := β) d j (x d) hj]
  have hstage_of : ∀ (d : ℕ) (a : (borelCohomology (ModuleCat.of ℂ ℂ) Z d : Type)),
      borelStageRestriction Z s (DirectSum.of A d a) =
        DirectSum.of (borelStageFamily Z s) d (borelStageComponent Z s d a) := by
    intro d a
    rw [← DirectSum.lof_eq_of ℂ ℕ A d a]
    rw [borelStageRestriction_of Z s d a]
    rw [DirectSum.lof_eq_of ℂ ℕ (borelStageFamily Z s) d
      (borelStageComponent Z s d a)]
  have hu_of : u = DirectSum.of A (k + 2) (u (k + 2)) := hhomog_of A (k + 2) u hu
  have hres_of_homog : ∀ (v : BorelCohomologyRing Z ℂ) (d : ℕ),
      (∀ j, j ≠ d → v j = 0) →
      borelGlobalRes Z v = DirectSum.of O d (borelStageRes Z d d (v d)) := by
    intro v d hv
    calc
      borelGlobalRes Z v = borelGlobalRes Z (DirectSum.of A d (v d)) :=
        congrArg (borelGlobalRes Z) (hhomog_of A d v hv)
      _ = DirectSum.of O d (borelStageRes Z d d (v d)) := by
        dsimp only [A, O]
        exact borelGlobalRes_of Z d (v d)
  have hres_stage_homog : ∀ (v : BorelCohomologyRing Z ℂ) (d : ℕ),
      (∀ j, j ≠ d → v j = 0) →
      borelGlobalRes Z v =
        DirectSum.of O d (borelStageRes Z s d (borelStageComponent Z s d (v d))) := by
    intro v d hv
    calc
      borelGlobalRes Z v = DirectSum.of O d (borelStageRes Z d d (v d)) :=
        hres_of_homog v d hv
      _ = DirectSum.of O d (borelStageRes Z s d (borelStageComponent Z s d (v d))) := by
        congr 1
        exact (borelStageRes_stageComponent Z s d (v d)).symm
  have hstage_inj_homog : ∀ {w w' : BorelCohomologyRing Z ℂ} (d : ℕ), d < s →
      (∀ j, j ≠ d → w j = 0) → (∀ j, j ≠ d → w' j = 0) →
      borelStageRestriction Z s w = borelStageRestriction Z s w' → w = w' := by
    intro w w' d hd hw hw' heq
    have hw_of := hhomog_of A d w hw
    have hw'_of := hhomog_of A d w' hw'
    have h1 : borelStageRestriction Z s w =
        DirectSum.of (borelStageFamily Z s) d (borelStageComponent Z s d (w d)) := by
      calc
        borelStageRestriction Z s w =
            borelStageRestriction Z s (DirectSum.of A d (w d)) :=
          congrArg (borelStageRestriction Z s) hw_of
        _ = DirectSum.of (borelStageFamily Z s) d (borelStageComponent Z s d (w d)) :=
          hstage_of d (w d)
    have h2 : borelStageRestriction Z s w' =
        DirectSum.of (borelStageFamily Z s) d (borelStageComponent Z s d (w' d)) := by
      calc
        borelStageRestriction Z s w' =
            borelStageRestriction Z s (DirectSum.of A d (w' d)) :=
          congrArg (borelStageRestriction Z s) hw'_of
        _ = DirectSum.of (borelStageFamily Z s) d (borelStageComponent Z s d (w' d)) :=
          hstage_of d (w' d)
    rw [h1, h2] at heq
    have hcomp : borelStageComponent Z s d (w d) = borelStageComponent Z s d (w' d) :=
      DirectSum.of_injective (β := borelStageFamily Z s) d heq
    have hinj : Function.Injective (borelStageComponent Z s d) := by
      rw [borelStageComponent_of_lt (show ¬ s ≤ d by omega)]
      exact (LinearEquiv.ofBijective _ _).symm.injective
    have hwd : w d = w' d := hinj hcomp
    rw [hw_of, hw'_of, hwd]
  have hlam_stage : borelStageRestriction Z s (borelLambda Z ℂ) =
      DirectSum.of (borelStageFamily Z s) 2 lamB :=
    borelStageRestriction_borelLambda Z s
  have hEuler : borelStageEulerClass Z s = -lamB :=
    borelStageEulerClass_eq_neg_pullback Z s
  have hstage_prod_lambda : ∀ (v : BorelCohomologyRing Z ℂ), (∀ j, j ≠ k → v j = 0) →
      borelStageRestriction Z s (borelLambda Z ℂ * v) =
        DirectSum.of (borelStageFamily Z s) (k + 2)
          (borelStageCupWith Z s lamB k
            (borelStageComponent Z s k (v k))) := by
    intro v hv
    have hv_of := hhomog_of A k v hv
    have hv_stage : borelStageRestriction Z s v =
        DirectSum.of (borelStageFamily Z s) k (borelStageComponent Z s k (v k)) := by
      calc
        borelStageRestriction Z s v =
            borelStageRestriction Z s (DirectSum.of A k (v k)) :=
          congrArg (borelStageRestriction Z s) hv_of
        _ = DirectSum.of (borelStageFamily Z s) k (borelStageComponent Z s k (v k)) :=
          hstage_of k (v k)
    rw [borelLambda_comm, borelStageRestriction_mul, hv_stage, hlam_stage]
    exact borelStage_mul_lambda_cupWith Z s k (borelStageComponent Z s k (v k))
  have hhomog_mul_lambda : ∀ (w : BorelCohomologyRing Z ℂ) (d : ℕ),
      (∀ j, j ≠ d → w j = 0) →
      ∀ j, j ≠ d + 2 → (borelLambda Z ℂ * w) j = 0 := by
    intro w d hw j hj
    have hw_of := hhomog_of A d w hw
    have hlam_of : borelLambda Z ℂ = DirectSum.of A 2 (borelLambda Z ℂ 2) :=
      (of_borelLambda_two Z ℂ).symm
    rw [hlam_of, hw_of, DirectSum.of_mul_of, borelCohomologyGRing_mul]
    exact DirectSum.of_eq_of_ne (β := A) (2 + d) j _ (fun hji => hj (by omega))
  have hcup_lam_res_zero : ∀ (x : (borelApproximation Z s).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k),
      borelStageRes Z s (k + 2) (borelStageCupWith Z s lamB k x) = 0 := by
    intro x
    have hEuler_cup : borelStageCupWith Z s (borelStageEulerClass Z s) k x =
        -borelStageCupWith Z s lamB k x := by
      rw [hEuler, borelStageCupWith_neg]
    have hzero : borelStageRes Z s (k + 2)
        (borelStageCupWith Z s (borelStageEulerClass Z s) k x) = 0 := by
      have hex := (borelStageGysinExact Z s k (by dsimp only [s]; omega)
        (by dsimp only [s]; omega)).1
      exact (hex _).mpr ⟨x, rfl⟩
    rw [hEuler_cup, map_neg] at hzero
    exact neg_eq_zero.mp hzero
  constructor
  · intro hres0
    have hu_stage_zero :
        borelStageRes Z s (k + 2) (borelStageComponent Z s (k + 2) (u (k + 2))) = 0 := by
      rw [borelStageRes_stageComponent Z s (k + 2) (u (k + 2))]
      have hc : (borelGlobalRes Z u) (k + 2) = 0 := by rw [hres0]; rfl
      have hres_u := hres_of_homog u (k + 2) hu
      rw [hres_u, DirectSum.of_eq_same] at hc
      exact hc
    have hex := (borelStageGysinExact Z s k (by dsimp only [s]; omega)
      (by dsimp only [s]; omega)).1
    obtain ⟨v_s, hv_s⟩ := (hex (borelStageComponent Z s (k + 2) (u (k + 2)))).mp hu_stage_zero
    let e : (borelApproximation Z s).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k ≃ₗ[ℂ]
        (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type) :=
      LinearEquiv.ofBijective
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ)
          (finiteModelInclusion Z k s (Nat.le_of_lt (Nat.lt_of_not_ge hnsk))) k).hom
        (finiteBorelCohomologyStability Z k s k
          (Nat.le_of_lt (Nat.lt_of_not_ge hnsk)) (by omega))
    let v_k : (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type) := e v_s
    let v : BorelCohomologyRing Z ℂ := DirectSum.of A k v_k
    have hv_hom : ∀ j, j ≠ k → v j = 0 := by
      intro j hj
      dsimp only [v]
      exact DirectSum.of_eq_of_ne (β := A) k j v_k hj
    have hv_lift : borelStageComponent Z s k v_k = v_s := by
      dsimp only [v_k]
      rw [borelStageComponent_of_lt hnsk]
      exact e.symm_apply_apply v_s
    have hstage_v : borelStageRestriction Z s v =
        DirectSum.of (borelStageFamily Z s) k v_s := by
      calc
        borelStageRestriction Z s v =
            DirectSum.of (borelStageFamily Z s) k (borelStageComponent Z s k v_k) := by
          dsimp only [v]
          exact hstage_of k v_k
        _ = DirectSum.of (borelStageFamily Z s) k v_s := by rw [hv_lift]
    have hstage_lam_v : borelStageRestriction Z s (borelLambda Z ℂ * v) =
        DirectSum.of (borelStageFamily Z s) (k + 2)
          (borelStageCupWith Z s lamB k v_s) := by
      rw [borelLambda_comm, borelStageRestriction_mul, hstage_v, hlam_stage]
      exact borelStage_mul_lambda_cupWith Z s k v_s
    have hcup_lam : borelStageCupWith Z s lamB k v_s =
        -borelStageComponent Z s (k + 2) (u (k + 2)) := by
      have hneg : -borelStageCupWith Z s lamB k v_s =
          borelStageComponent Z s (k + 2) (u (k + 2)) := by
        rw [← borelStageCupWith_neg Z s lamB k v_s, ← hEuler]
        exact hv_s
      have h := congrArg Neg.neg hneg
      simpa using h
    have hv_neg_of : (-v) = DirectSum.of A k (-v_k) := by
      dsimp only [v]
      exact hof_neg A k v_k
    have hv_neg_hom : ∀ j, j ≠ k → (-v) j = 0 := by
      intro j hj
      rw [hv_neg_of]
      exact DirectSum.of_eq_of_ne (β := A) k j (-v_k) hj
    have hw_hom : ∀ j, j ≠ k + 2 → (borelLambda Z ℂ * (-v)) j = 0 :=
      hhomog_mul_lambda (-v) k hv_neg_hom
    have hstage_u : borelStageRestriction Z s u =
        DirectSum.of (borelStageFamily Z s) (k + 2)
          (borelStageComponent Z s (k + 2) (u (k + 2))) := by
      calc
        borelStageRestriction Z s u =
            borelStageRestriction Z s (DirectSum.of A (k + 2) (u (k + 2))) :=
          congrArg (borelStageRestriction Z s) hu_of
        _ = DirectSum.of (borelStageFamily Z s) (k + 2)
            (borelStageComponent Z s (k + 2) (u (k + 2))) :=
          hstage_of (k + 2) (u (k + 2))
    have hstage_target : borelStageRestriction Z s (borelLambda Z ℂ * (-v)) =
        borelStageRestriction Z s u := by
      rw [mul_neg, map_neg, hstage_lam_v, hstage_u, hcup_lam, hof_neg, neg_neg]
    exact ⟨-v, hv_neg_hom,
      hstage_inj_homog (w := borelLambda Z ℂ * (-v)) (w' := u) (k + 2) hks2 hw_hom hu hstage_target⟩
  · rintro ⟨v, hv_hom, rfl⟩
    have hprod_hom : ∀ j, j ≠ k + 2 → (borelLambda Z ℂ * v) j = 0 :=
      hhomog_mul_lambda v k hv_hom
    have hstage_prod := hstage_prod_lambda v hv_hom
    have hprod_of : borelLambda Z ℂ * v =
        DirectSum.of A (k + 2) ((borelLambda Z ℂ * v) (k + 2)) :=
      hhomog_of A (k + 2) (borelLambda Z ℂ * v) hprod_hom
    have hstage_comp_eq :
        borelStageComponent Z s (k + 2) ((borelLambda Z ℂ * v) (k + 2)) =
          borelStageCupWith Z s lamB k (borelStageComponent Z s k (v k)) := by
      have h1' : borelStageRestriction Z s (borelLambda Z ℂ * v) =
          DirectSum.of (borelStageFamily Z s) (k + 2)
            (borelStageComponent Z s (k + 2) ((borelLambda Z ℂ * v) (k + 2))) := by
        calc
          borelStageRestriction Z s (borelLambda Z ℂ * v) =
              borelStageRestriction Z s
                (DirectSum.of A (k + 2) ((borelLambda Z ℂ * v) (k + 2))) :=
            congrArg (borelStageRestriction Z s) hprod_of
          _ = DirectSum.of (borelStageFamily Z s) (k + 2)
              (borelStageComponent Z s (k + 2) ((borelLambda Z ℂ * v) (k + 2))) :=
            hstage_of (k + 2) ((borelLambda Z ℂ * v) (k + 2))
      exact DirectSum.of_injective (β := borelStageFamily Z s) (k + 2)
        (h1'.symm.trans hstage_prod)
    have hres_zero : borelStageRes Z s (k + 2)
        (borelStageComponent Z s (k + 2) ((borelLambda Z ℂ * v) (k + 2))) = 0 := by
      rw [hstage_comp_eq]
      exact hcup_lam_res_zero (borelStageComponent Z s k (v k))
    rw [hres_stage_homog (borelLambda Z ℂ * v) (k + 2) hprod_hom, hres_zero]
    exact map_zero (DirectSum.of O (k + 2))

end HodgeAtoms
