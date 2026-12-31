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
import HodgeAtoms.Nodes.def.iritani.borel_stage_mul_lambda_cupwith
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_stability

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Exactness of the global Borel Gysin sequence at ordinary cohomology: a homogeneous Borel
class annihilated by `λ` is the Gysin boundary of a class one degree higher. -/
theorem borelGlobalGysinLamExact (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] (k : ℕ) (u : BorelCohomologyRing Z ℂ)
    (hu : ∀ j, j ≠ k → u j = 0) :
    borelLambda Z ℂ * u = 0 ↔
      ∃ a : OrdinaryCohomologyRing Z ℂ, (∀ j, j ≠ k + 1 → a j = 0) ∧
        borelGlobalDel Z a = u := by
  classical
  let A : ℕ → Type := fun j => (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)
  let O : ℕ → Type := fun j =>
    ((TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)
  let s := k + 2
  let lamB : (borelApproximation Z s).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2 :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (TopCat.ofHom (finiteModelProjectiveProjection Z s)) 2).hom (weightOneChernClass s)
  have hnsk : ¬ s ≤ k := by dsimp only [s]; omega
  have hnss : ¬ s ≤ k + 1 := by dsimp only [s]; omega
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
  have hu_of : u = DirectSum.of A k (u k) := hhomog_of A k u hu
  have hlam_stage : borelStageRestriction Z s (borelLambda Z ℂ) =
      DirectSum.of (borelStageFamily Z s) 2 lamB :=
    borelStageRestriction_borelLambda Z s
  have hEuler : borelStageEulerClass Z s = -lamB :=
    borelStageEulerClass_eq_neg_pullback Z s
  have hinj_k : Function.Injective (borelStageComponent Z s k) := by
    rw [borelStageComponent_of_lt hnsk]
    exact (LinearEquiv.ofBijective _ _).symm.injective
  have hstageComp_stab :
      ∀ y : (borelApproximation Z s).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k,
        borelStageComponent Z s k
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k s (by omega)) y) = y := by
    intro y
    let e := LinearEquiv.ofBijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (finiteModelInclusion Z k s (Nat.le_of_lt (Nat.lt_of_not_ge hnsk))) k).hom
      (finiteBorelCohomologyStability Z k s k
        (Nat.le_of_lt (Nat.lt_of_not_ge hnsk)) (by omega))
    have hy : (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k s (by omega)) y = e y := by
      rw [borelStabilityEquiv_apply]
      rfl
    rw [borelStageComponent_of_lt hnsk]
    change e.symm ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k s (by omega)) y) = y
    rw [hy]
    exact e.symm_apply_apply y
  have hcomp_self_inj : Function.Injective (borelStageComponent Z s s) := by
    intro x y hxy
    have hxy' : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z s s le_rfl) s).hom
          (show (borelApproximation Z s).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) s from x) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z s s le_rfl) s).hom
          (show (borelApproximation Z s).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) s from y) := by
      rw [← borelStageComponent_of_le le_rfl]
      exact hxy
    rw [finiteModelInclusion_self] at hxy'
    have hmap : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (𝟙 (borelApproximation Z s)) s).hom = LinearMap.id := by
      rw [TopCat.singularCohomologyMap_id]
      rfl
    rw [hmap] at hxy'
    exact hxy'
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
  have hcup_euler_zero_of_del : ∀ (a : (TopCat.of Z).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (k + 1)),
      borelStageCupWith Z s (borelStageEulerClass Z s) k
        (borelStageDel Z s k (by omega) a) = 0 := by
    intro a
    have hex := (borelStageGysinExact Z s k (by dsimp only [s]; omega)
      (by dsimp only [s]; omega)).2.1
    exact (hex _).mpr ⟨a, rfl⟩
  constructor
  · intro hzero
    have hstage_zero : borelStageRestriction Z s (borelLambda Z ℂ * u) = 0 := by
      rw [hzero, map_zero]
    have hstage_lam_u := hstage_prod_lambda u hu
    rw [hstage_lam_u] at hstage_zero
    have hcup_lam_zero : borelStageCupWith Z s lamB k
        (borelStageComponent Z s k (u k)) = 0 := by
      have hc := congrArg (fun x : DirectSum ℕ (borelStageFamily Z s) => x (k + 2))
        hstage_zero
      simpa [DirectSum.of_eq_same] using hc
    have hcup_euler_zero : borelStageCupWith Z s (borelStageEulerClass Z s) k
        (borelStageComponent Z s k (u k)) = 0 := by
      rw [hEuler, borelStageCupWith_neg, hcup_lam_zero, neg_zero]
    have hex := (borelStageGysinExact Z s k (by dsimp only [s]; omega)
      (by dsimp only [s]; omega)).2.1
    obtain ⟨a_m, ha_s⟩ := (hex (borelStageComponent Z s k (u k))).mp hcup_euler_zero
    let a : OrdinaryCohomologyRing Z ℂ := DirectSum.of O (k + 1) a_m
    have ha_hom : ∀ j, j ≠ k + 1 → a j = 0 := by
      intro j hj
      dsimp only [a]
      exact DirectSum.of_eq_of_ne (β := O) (k + 1) j a_m hj
    have hy_eq : borelStageDel Z (k + 2) k (by omega) a_m =
        borelStageComponent Z s k (u k) := ha_s
    have hglobalDel_a : borelGlobalDel Z a =
        DirectSum.of A k
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k s (by omega))
            (borelStageComponent Z s k (u k))) := by
      dsimp only [a]
      rw [borelGlobalDel_of_succ Z k a_m]
      simp only [hy_eq]
      dsimp only [A, s]
    have hstab_eq : (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k s (by omega))
        (borelStageComponent Z s k (u k)) = u k := by
      apply hinj_k
      exact hstageComp_stab (borelStageComponent Z s k (u k))
    refine ⟨a, ha_hom, ?_⟩
    rw [hglobalDel_a, hstab_eq]
    exact hu_of.symm
  · rintro ⟨a, ha_hom, rfl⟩
    have ha_of : a = DirectSum.of O (k + 1) (a (k + 1)) :=
      hhomog_of O (k + 1) a ha_hom
    have hdel_eq : borelGlobalDel Z a =
        DirectSum.of A k
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k s (by omega))
            (borelStageDel Z (k + 2) k (by omega) (a (k + 1)))) := by
      conv_lhs => rw [ha_of]
      rw [borelGlobalDel_of_succ Z k (a (k + 1))]
    have hu_hom : ∀ j, j ≠ k → (borelGlobalDel Z a) j = 0 := by
      intro j hj
      rw [hdel_eq, DirectSum.of_eq_of_ne (β := A) k j _ hj]
    have hu_del_of : borelGlobalDel Z a =
        DirectSum.of A k ((borelGlobalDel Z a) k) := hhomog_of A k _ hu_hom
    have hu_k_eq : (borelGlobalDel Z a) k =
        (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k s (by omega))
          (borelStageDel Z (k + 2) k (by omega) (a (k + 1))) := by
      have hc := congrArg (fun x : DirectSum ℕ A => x k) hdel_eq
      simpa [DirectSum.of_eq_same] using hc
    have hcomp_u_k : borelStageComponent Z s k ((borelGlobalDel Z a) k) =
        borelStageDel Z (k + 2) k (by omega) (a (k + 1)) := by
      rw [hu_k_eq]
      exact hstageComp_stab _
    have hstage_prod := hstage_prod_lambda (borelGlobalDel Z a) hu_hom
    have hstage_prod_u : borelStageRestriction Z s
        (borelLambda Z ℂ * (borelGlobalDel Z a)) =
        DirectSum.of (borelStageFamily Z s) (k + 2)
          (borelStageCupWith Z s lamB k
            (borelStageDel Z (k + 2) k (by omega) (a (k + 1)))) := by
      rw [hstage_prod, hcomp_u_k]
    have hcup_euler_zero := hcup_euler_zero_of_del (a (k + 1))
    have hcup_lam_zero : borelStageCupWith Z s lamB k
        (borelStageDel Z (k + 2) k (by omega) (a (k + 1))) = 0 := by
      have hneg : borelStageCupWith Z s (borelStageEulerClass Z s) k
          (borelStageDel Z (k + 2) k (by omega) (a (k + 1))) =
          -borelStageCupWith Z s lamB k
            (borelStageDel Z (k + 2) k (by omega) (a (k + 1))) := by
        rw [hEuler, borelStageCupWith_neg]
      rw [hneg] at hcup_euler_zero
      exact neg_eq_zero.mp hcup_euler_zero
    have hstage_zero : borelStageRestriction Z s
        (borelLambda Z ℂ * (borelGlobalDel Z a)) = 0 := by
      rw [hstage_prod_u, hcup_lam_zero]
      exact map_zero (DirectSum.of (borelStageFamily Z s) (k + 2))
    have hprod_hom : ∀ j, j ≠ k + 2 →
        (borelLambda Z ℂ * (borelGlobalDel Z a)) j = 0 :=
      hhomog_mul_lambda (borelGlobalDel Z a) k hu_hom
    have hprod_of : borelLambda Z ℂ * (borelGlobalDel Z a) =
        DirectSum.of A (k + 2) ((borelLambda Z ℂ * (borelGlobalDel Z a)) (k + 2)) :=
      hhomog_of A (k + 2) _ hprod_hom
    have hstage_comp_zero :
        borelStageComponent Z s (k + 2)
          ((borelLambda Z ℂ * (borelGlobalDel Z a)) (k + 2)) = 0 := by
      have h1' : borelStageRestriction Z s
          (borelLambda Z ℂ * (borelGlobalDel Z a)) =
          DirectSum.of (borelStageFamily Z s) (k + 2)
            (borelStageComponent Z s (k + 2)
              ((borelLambda Z ℂ * (borelGlobalDel Z a)) (k + 2))) := by
        calc
          borelStageRestriction Z s (borelLambda Z ℂ * (borelGlobalDel Z a)) =
              borelStageRestriction Z s
                (DirectSum.of A (k + 2)
                  ((borelLambda Z ℂ * (borelGlobalDel Z a)) (k + 2))) :=
            congrArg (borelStageRestriction Z s) hprod_of
          _ = DirectSum.of (borelStageFamily Z s) (k + 2)
              (borelStageComponent Z s (k + 2)
                ((borelLambda Z ℂ * (borelGlobalDel Z a)) (k + 2))) :=
            hstage_of (k + 2) _
      rw [h1'] at hstage_zero
      exact DirectSum.of_injective (β := borelStageFamily Z s) (k + 2)
        (hstage_zero.trans (map_zero (DirectSum.of (borelStageFamily Z s) (k + 2))).symm)
    have hcomp_eq_zero : (borelLambda Z ℂ * (borelGlobalDel Z a)) (k + 2) = 0 :=
      hcomp_self_inj (by simpa using hstage_comp_zero)
    rw [hprod_of, hcomp_eq_zero]
    exact map_zero (DirectSum.of A (k + 2))

end HodgeAtoms
