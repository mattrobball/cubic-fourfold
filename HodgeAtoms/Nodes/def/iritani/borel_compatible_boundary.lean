module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.borel_gysin_global
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.def.iritani.borel_gysin_global.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_gysin.boundary.api
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_zero_surjective
import HodgeAtoms.Nodes.def.iritani.borel_stage_res_stage_component
import HodgeAtoms.Nodes.def.iritani.borel_stage_mul_lambda_cupwith
import HodgeAtoms.Nodes.def.iritani.borel_global_res_mul
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

local notation "C₀" => ModuleCat.of ℂ ℂ

/-- Choose the same stable stage in all degrees where ordinary classes and
their degree-two products can occur. No comparison of Thom classes between
different stages is needed for the projection formula. -/
theorem exists_borel_compatible_boundary (Z : Type) [TopologicalSpace Z]
    [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (n : ℕ)
    (htop : ∀ (x : OrdinaryCohomologyRing Z ℂ) j, 2 * n < j → x j = 0) :
    ∃ δ : OrdinaryCohomologyRing Z ℂ →ₗ[ℂ] BorelCohomologyRing Z ℂ,
      (∀ (k : ℕ) (x : OrdinaryCohomologyRing Z ℂ), (∀ i, i ≠ k → x i = 0) →
        ∀ i, i + 1 ≠ k → δ x i = 0) ∧
      (∀ (k : ℕ) (u : BorelCohomologyRing Z ℂ), (∀ i, i ≠ k → u i = 0) →
        (borelLambda Z ℂ * u = 0 ↔ ∃ x : OrdinaryCohomologyRing Z ℂ,
          (∀ i, i ≠ k + 1 → x i = 0) ∧ δ x = u)) ∧
      (∀ (k : ℕ) (x : OrdinaryCohomologyRing Z ℂ), (∀ i, i ≠ k → x i = 0) →
        (δ x = 0 ↔ ∃ u : BorelCohomologyRing Z ℂ,
          (∀ i, i ≠ k → u i = 0) ∧ borelGlobalRes Z u = x)) ∧
      ∀ (a : borelRingFamily Z 2) (x : OrdinaryCohomologyRing Z ℂ),
        let t := DirectSum.of (borelRingFamily Z) 2 a
        δ (borelGlobalRes Z t * x) = t * δ x := by
  let A := borelRingFamily Z
  let O := fun k : ℕ => ((TopCat.of Z).singularCohomology C₀ ℂ C₀ k : Type)
  let S := fun k : ℕ => max (2 * n + 5) (k + 3)
  have big (k : ℕ) : k + 2 < S k := by dsimp [S]; omega
  have bij (s k : ℕ) (hk : k < s) : Function.Bijective (borelStageComponent Z s k) := by
    rw [borelStageComponent_of_lt (by omega : ¬ s ≤ k)]
    exact (LinearEquiv.ofBijective _ _).symm.bijective
  let d (k : ℕ) : O (k + 1) →ₗ[ℂ] A k :=
    ((LinearEquiv.ofBijective (borelStageComponent Z (S k) k)
      (bij (S k) k (by have := big k; omega))).symm.toLinearMap).comp
        (borelStageDel Z (S k) k (by have := big k; omega))
  have step (k s : ℕ) (hs : S k = s) (x : O (k + 1)) :
      borelStageComponent Z s k (d k x) =
        borelStageDel Z s k (by have := big k; omega) x := by
    subst s
    exact (LinearEquiv.ofBijective (borelStageComponent Z (S k) k)
      (bij _ _ (by have := big k; omega))).apply_symm_apply _
  let D : ∀ k, O k →ₗ[ℂ] BorelCohomologyRing Z ℂ
    | 0 => 0
    | k + 1 => (DirectSum.lof ℂ ℕ A k).comp (d k)
  let δ := DirectSum.toModule ℂ ℕ (BorelCohomologyRing Z ℂ) D
  have ev (k : ℕ) (x : O k) : δ (DirectSum.of O k x) = D k x := by
    rw [← DirectSum.lof_eq_of ℂ ℕ O]
    exact DirectSum.toModule_lof ℂ k x
  have ev0 (x : O 0) : δ (DirectSum.of O 0 x) = 0 := ev 0 x
  have evs (k : ℕ) (x : O (k + 1)) :
      δ (DirectSum.of O (k + 1) x) = DirectSum.of A k (d k x) := ev _ x
  have single (V : ℕ → Type) [∀ i, AddCommGroup (V i)] (k : ℕ) (x : DirectSum ℕ V)
      (hx : ∀ i, i ≠ k → x i = 0) : x = DirectSum.of V k (x k) := by
    apply DirectSum.ext
    intro i
    by_cases hi : i = k
    · subst i; rw [DirectSum.of_eq_same]
    rw [hx i hi, DirectSum.of_eq_of_ne (β := V) k i _ hi]
  have stage (s k : ℕ) (u : A k) : borelStageRestriction Z s (DirectSum.of A k u) =
      DirectSum.of (borelStageFamily Z s) k (borelStageComponent Z s k u) :=
    borelStageRestriction_of Z s k u
  have compare (s i j : ℕ) (he : i = j) (hs : i < s) (x : A i) (y : A j)
      (h : borelStageRestriction Z s (DirectSum.of A i x) =
        borelStageRestriction Z s (DirectSum.of A j y)) :
      DirectSum.of A i x = DirectSum.of A j y := by
    subst j
    rw [stage, stage] at h
    exact congrArg (DirectSum.of A i) ((bij s i hs).1
      (DirectSum.of_injective (β := borelStageFamily Z s) i h))
  have ker (k : ℕ) (x : OrdinaryCohomologyRing Z ℂ) (hx : ∀ i, i ≠ k → x i = 0) :
      δ x = 0 ↔ ∃ u : BorelCohomologyRing Z ℂ,
        (∀ i, i ≠ k → u i = 0) ∧ borelGlobalRes Z u = x := by
    rw [single O k x hx]
    cases k with
    | zero =>
      obtain ⟨u, hu⟩ : ∃ b : A 0, borelStageRes Z 0 0 b = (x 0) :=
        borelStageRes_zero_surjective Z (x 0)
      exact iff_of_true (ev0 _) ⟨DirectSum.of A 0 u,
        fun i hi => DirectSum.of_eq_of_ne (β := A) 0 i _ hi, by rw [borelGlobalRes_of, hu]⟩
    | succ k =>
      have hb := big k
      have ex := (borelStageGysinExact Z (S k) k (by omega) (by omega)).2.2
      rw [evs]
      constructor
      · intro h
        have hd := DirectSum.of_injective (β := A) k
          (h.trans (map_zero (DirectSum.of A k)).symm)
        obtain ⟨u, hu⟩ := (ex (x (k + 1))).mp (by rw [← step k (S k) rfl, hd, map_zero])
        obtain ⟨v, hv⟩ := (bij (S k) (k + 1) (by omega)).2 u
        refine ⟨DirectSum.of A (k + 1) v, fun i hi =>
          DirectSum.of_eq_of_ne (β := A) _ i _ hi, ?_⟩
        rw [borelGlobalRes_of, ← borelStageRes_stageComponent Z (S k), hv, hu]
      · rintro ⟨v, hv, he⟩
        rw [single A _ v hv, borelGlobalRes_of] at he
        have hres := DirectSum.of_injective (β := O) (k + 1) he
        have hd : d k (x (k + 1)) = 0 := by
          apply (bij (S k) k (by omega)).1
          rw [step k _ rfl, map_zero]
          exact (ex _).mpr ⟨_, (borelStageRes_stageComponent Z (S k) _ _).trans hres⟩
        rw [hd, map_zero]
  refine ⟨δ, ?_, ?_, ker, ?_⟩
  · intro k x hx i hi
    rw [single O k x hx]
    cases k with
    | zero => rw [ev0]; rfl
    | succ k =>
      rw [evs]
      exact DirectSum.of_eq_of_ne (β := A) k i _ (by omega)
  · intro k u hu
    have hb := big k
    let s := S k
    have hb' : k + 2 < s := hb
    let v := u k
    let b : borelStageFamily Z s 2 :=
      (TopCat.singularCohomologyMap (R := C₀) (k := ℂ) (M := C₀)
        (TopCat.ofHom (finiteModelProjectiveProjection Z s)) 2).hom (weightOneChernClass s)
    have prod : borelStageRestriction Z s (borelLambda Z ℂ * u) =
        DirectSum.of (borelStageFamily Z s) (k + 2)
          (borelStageCupWith Z s b k (borelStageComponent Z s k v)) := by
      rw [borelLambda_comm, borelStageRestriction_mul, single A k u hu, stage,
        borelStageRestriction_borelLambda]
      exact borelStage_mul_lambda_cupWith Z s k _
    have test : borelLambda Z ℂ * u = 0 ↔
        borelStageCupWith Z s (borelStageEulerClass Z s) k (borelStageComponent Z s k v) = 0 := by
      have he : borelStageEulerClass Z s = -b := borelStageEulerClass_eq_neg_pullback Z s
      rw [he, borelStageCupWith_neg, neg_eq_zero]
      constructor
      · intro h
        rw [h, map_zero] at prod
        exact DirectSum.of_injective (β := borelStageFamily Z s) (k + 2)
          (prod.symm.trans (map_zero _).symm)
      · intro h
        rw [h, map_zero] at prod
        rw [single A k u hu, ← of_borelLambda_two Z ℂ, DirectSum.of_mul_of,
          ← map_zero (DirectSum.of A (2 + k))]
        apply compare s _ _ rfl (by omega)
        rw [map_zero, map_zero, ← DirectSum.of_mul_of, of_borelLambda_two]
        exact (congrArg (fun z => borelStageRestriction Z s (borelLambda Z ℂ * z))
          (single A k u hu).symm).trans prod
    rw [test, (borelStageGysinExact Z s k (by omega) (by omega)).2.1 _]
    constructor
    · rintro ⟨x, hx⟩
      have hd : d k x = u k := (bij s k (by omega)).1 ((step k s rfl x).trans hx)
      refine ⟨DirectSum.of O (k + 1) x, fun i hi =>
        DirectSum.of_eq_of_ne (β := O) _ i _ hi, ?_⟩
      rw [evs, hd]
      exact (single A k u hu).symm
    · rintro ⟨x, hx, he⟩
      rw [single O _ x hx, evs] at he
      have hd : d k (x (k + 1)) = v :=
        (DirectSum.of_eq_same (β := A) k _).symm.trans
          (congrArg (fun z : BorelCohomologyRing Z ℂ => z k) he)
      exact ⟨x (k + 1), (step k s rfl _).symm.trans (congrArg (borelStageComponent Z s k) hd)⟩
  · intro a x t
    refine DirectSum.induction_on x (by rw [mul_zero, map_zero, mul_zero]) ?_
      (fun x y hx hy => by rw [mul_add, map_add, hx, hy, map_add, mul_add])
    intro k y
    cases k with
    | zero =>
      obtain ⟨v, hv⟩ : ∃ b : A 0, borelStageRes Z 0 0 b = y :=
        borelStageRes_zero_surjective Z y
      have hr : borelGlobalRes Z (DirectSum.of A 0 v) = DirectSum.of O 0 y := by
        rw [borelGlobalRes_of, hv]
      rw [ev0, mul_zero, ← hr, ← borelGlobalRes_mul]
      have ht : ∀ i, i ≠ 2 → (t * DirectSum.of A 0 v) i = 0 := by
        intro i hi
        dsimp only [t]
        rw [DirectSum.of_mul_of]
        exact DirectSum.of_eq_of_ne (β := A) 2 i _ hi
      refine (ker 2 _ ?_).mpr ⟨_, ht, rfl⟩
      intro i hi
      rw [single A 2 _ ht, borelGlobalRes_of]
      exact DirectSum.of_eq_of_ne (β := O) 2 i _ hi
    | succ k =>
      by_cases hk : 2 * n < k + 1
      · have hy : y = 0 := (DirectSum.of_eq_same (β := O) (k + 1) y).symm.trans
          (htop (DirectSum.of O (k + 1) y) _ hk)
        rw [hy, map_zero, mul_zero, map_zero, mul_zero]
      let s := S k
      have hs : S (k + 2) = s := by dsimp [s, S]; omega
      have hb : k + 2 < s := big k
      dsimp only [t]
      rw [borelGlobalRes_of, ordinaryCohomologyRing_of_mul_of Z
        (by omega : 2 + (k + 1) = k + 2 + 1), evs, evs, DirectSum.of_mul_of]
      apply compare s _ _ (by omega) hb
      rw [stage, step (k + 2) s hs, ← DirectSum.of_mul_of, borelStageRestriction_mul,
        stage, stage, step k s rfl, ← borelStageRes_stageComponent Z s 2 a]
      have h := borelStageDel_cup_two Z s k (by omega) (borelStageComponent Z s 2 a) y
      refine (congrArg (DirectSum.of (borelStageFamily Z s) (k + 2)) h).trans ?_
      exact (ordinaryCohomologyRing_of_mul_of ↥(borelApproximation Z s)
        (by omega : 2 + k = k + 2) _ _).symm

end HodgeAtoms

