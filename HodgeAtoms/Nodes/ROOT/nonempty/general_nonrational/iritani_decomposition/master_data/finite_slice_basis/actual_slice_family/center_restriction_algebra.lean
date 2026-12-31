module

public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_cohomology_stability
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.cup_power_neg_shift

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

local notation "pull" => fun {A B : TopCat} (f : A ⟶ B) (q : ℕ) =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f q).hom

/-- Lift of the positive-exponent exceptional integrand two stages up: the stability lift
from stage `k = 2 * l + q` to stage `k + 2` of `P_k^l ∪ π̂_k^* b` (with `P_k` the stage-`k`
lift of `p̂`) is `P_{k+2}^l ∪ π̂_{k+2}^* b`, with `P_{k+2}` the stable representative of `p̂`. -/
theorem borelStage_integrandLift_pos {D Z : Type}
    [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (πhat : C(D, Z)) (hπ : ∀ (t : ℂˣ) (y : D), πhat (t • y) = t • πhat y)
    (htrivZ : ∀ (t : ℂˣ) (z : Z), t • z = z)
    (pHat : borelCohomology (ModuleCat.of ℂ ℂ) D 2) (q l : ℕ) (hl : l ≠ 0)
    (b : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) :
    (LinearEquiv.ofBijective
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
            (2 * l + q)).map
          (finiteModelInclusion D (2 * l + q) (2 * l + q + 2) (by omega)).op).hom)
        (finiteBorelCohomologyStability D (2 * l + q) (2 * l + q + 2) (2 * l + q)
          (by omega) (by omega))).symm
      ((borelApproximation D (2 * l + q)).singularCup ℂ (λ_ _).inv (λ_ _).hom
        (2 * l) q (2 * l + q) rfl
        ((singularCohomologyCupPower (borelApproximation D (2 * l + q))
          ((LinearEquiv.ofBijective
            (pull (finiteModelInclusion D 2 (2 * l + q) (by omega)) 2)
            (finiteBorelCohomologyStability D 2 (2 * l + q) 2 (by omega) (by decide))).symm
              pHat)).val l)
        (pull (borelApproximationMap πhat hπ (2 * l + q) ≫
          finiteModelProjection Z htrivZ (2 * l + q)) q b)) =
      (borelApproximation D (2 * l + q + 2)).singularCup ℂ (λ_ _).inv (λ_ _).hom
        (2 * l) q (2 * l + q) rfl
        ((singularCohomologyCupPower (borelApproximation D (2 * l + q + 2))
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 2 (2 * l + q + 2) (by omega)).symm
            pHat)).val l)
        (pull (borelApproximationMap πhat hπ (2 * l + q + 2) ≫
          finiteModelProjection Z htrivZ (2 * l + q + 2)) q b) := by
  set k := 2 * l + q with hkdef
  have hk2 : 2 ≤ k := by omega
  have hks : k ≤ k + 2 := by omega
  have hcomp_apply : ∀ {A B C : TopCat} (u : A ⟶ B) (v : B ⟶ C) (n : ℕ)
      (x : C.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
      pull u n (pull v n x) = pull (u ≫ v) n x := by
    intro A B C u v n x
    exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp u v n) x).symm
  have hpow : ∀ {A B : TopCat} (g : A ⟶ B)
      (P : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (m : ℕ),
      pull g (2 * m) ((singularCohomologyCupPower B P).val m) =
        (singularCohomologyCupPower A (pull g 2 P)).val m := by
    intro A B g P m
    induction m with
    | zero =>
      rw [(singularCohomologyCupPower B P).2.1,
        (singularCohomologyCupPower A (pull g 2 P)).2.1]
      exact TopCat.singularCohomologyMap_homologyπ_constSingularCocycle g ℂ (𝟙 _)
    | succ m ih =>
      rw [singularCohomologyCupPower_succ, singularCohomologyCupPower_succ]
      exact (TopCat.singularCup_naturality g ℂ (λ_ _).inv (λ_ _).hom (2 * m) 2
        (2 * (m + 1)) (by ring) _ _).symm.trans
        (congrArg (fun z => (A.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * m) 2
          (2 * (m + 1)) (by ring)) z (pull g 2 P)) ih)
  have hproj : finiteModelInclusion D k (k + 2) hks ≫
        (borelApproximationMap πhat hπ (k + 2) ≫ finiteModelProjection Z htrivZ (k + 2)) =
      borelApproximationMap πhat hπ k ≫ finiteModelProjection Z htrivZ k := by
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change finiteModelProjection Z htrivZ (k + 2)
        (borelApproximationMap πhat hπ (k + 2)
          (finiteModelInclusion D k (k + 2) hks (TauCeti.BalancedProduct.mk ℂˣ e y))) =
      finiteModelProjection Z htrivZ k
        (borelApproximationMap πhat hπ k (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [finiteModelInclusion_mk, borelApproximationMap_mk, borelApproximationMap_mk,
      finiteModelProjection_mk, finiteModelProjection_mk]
  have hP : pull (finiteModelInclusion D k (k + 2) hks) 2
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 2 (k + 2) (by omega)).symm pHat) =
      (LinearEquiv.ofBijective (pull (finiteModelInclusion D 2 k hk2) 2)
        (finiteBorelCohomologyStability D 2 k 2 hk2 (by decide))).symm pHat := by
    refine (LinearEquiv.eq_symm_apply _).2 ?_
    change pull (finiteModelInclusion D 2 k hk2) 2
        (pull (finiteModelInclusion D k (k + 2) hks) 2
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 2 (k + 2) (by omega)).symm pHat)) = pHat
    rw [hcomp_apply, finiteModelInclusion_trans]
    rw [← borelStabilityEquiv_apply]
    exact LinearEquiv.apply_symm_apply _ _
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  change _ = pull (finiteModelInclusion D k (k + 2) hks) k
    ((borelApproximation D (k + 2)).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) q k rfl _ _)
  rw [← TopCat.singularCup_naturality, hpow, hP, hcomp_apply, hproj]

/-- Lift of the zero-exponent exceptional integrand two stages up: for `l = 0` and a stage
`k` equal to `q`, the stability lift from stage `k` to stage `k + 2` of a class
heterogeneously equal to `π̂_q^* b` is the cup product of the zeroth power of the stable
representative of `p̂` with `π̂_{k+2}^* b`. -/
theorem borelStage_integrandLift_zero {D Z : Type}
    [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (πhat : C(D, Z)) (hπ : ∀ (t : ℂˣ) (y : D), πhat (t • y) = t • πhat y)
    (htrivZ : ∀ (t : ℂˣ) (z : Z), t • z = z)
    (pHat : borelCohomology (ModuleCat.of ℂ ℂ) D 2) (q l k : ℕ) (hl : l = 0) (hk : k = q)
    (hlk : 2 * l + q = k)
    (b : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)
    (α : borelCohomology (ModuleCat.of ℂ ℂ) D k)
    (hα : HEq α (pull (borelApproximationMap πhat hπ q ≫
      finiteModelProjection Z htrivZ q) q b)) :
    (LinearEquiv.ofBijective
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k).map
          (finiteModelInclusion D k (k + 2) (by omega)).op).hom)
        (finiteBorelCohomologyStability D k (k + 2) k (by omega) (by omega))).symm α =
      (borelApproximation D (k + 2)).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) q k hlk
        ((singularCohomologyCupPower (borelApproximation D (k + 2))
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 2 (k + 2) (by omega)).symm
            pHat)).val l)
        (pull (borelApproximationMap πhat hπ (k + 2) ≫
          finiteModelProjection Z htrivZ (k + 2)) q b) := by
  subst hl
  subst hk
  have hα' := eq_of_heq hα
  subst hα'
  have hcomp_apply : ∀ {A B C : TopCat} (u : A ⟶ B) (v : B ⟶ C) (n : ℕ)
      (x : C.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
      pull u n (pull v n x) = pull (u ≫ v) n x := by
    intro A B C u v n x
    exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp u v n) x).symm
  have hks : k ≤ k + 2 := by omega
  have hproj : finiteModelInclusion D k (k + 2) hks ≫
        (borelApproximationMap πhat hπ (k + 2) ≫ finiteModelProjection Z htrivZ (k + 2)) =
      borelApproximationMap πhat hπ k ≫ finiteModelProjection Z htrivZ k := by
    ext x
    refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
    change finiteModelProjection Z htrivZ (k + 2)
        (borelApproximationMap πhat hπ (k + 2)
          (finiteModelInclusion D k (k + 2) hks (TauCeti.BalancedProduct.mk ℂˣ e y))) =
      finiteModelProjection Z htrivZ k
        (borelApproximationMap πhat hπ k (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [finiteModelInclusion_mk, borelApproximationMap_mk, borelApproximationMap_mk,
      finiteModelProjection_mk, finiteModelProjection_mk]
  have hunit : (borelApproximation D (k + 2)).singularCup ℂ (λ_ _).inv (λ_ _).hom
      (2 * 0) k k hlk
      ((singularCohomologyCupPower (borelApproximation D (k + 2))
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 2 (k + 2) (by omega)).symm
          pHat)).val 0)
      (pull (borelApproximationMap πhat hπ (k + 2) ≫
        finiteModelProjection Z htrivZ (k + 2)) k b) =
      pull (borelApproximationMap πhat hπ (k + 2) ≫
        finiteModelProjection Z htrivZ (k + 2)) k b := by
    rw [(singularCohomologyCupPower (borelApproximation D (k + 2)) _).2.1]
    exact TopCat.singularCup_constSingularCocycle_left (borelApproximation D (k + 2)) ℂ
      (e := 𝟙 _) (η := 𝟙 _) (by simp) (by simp) (by omega) _
  rw [hunit]
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  change _ = pull (finiteModelInclusion D k (k + 2) hks) k _
  rw [hcomp_apply, hproj]

/-- Restriction to the fixed centre at a finite Borel stage, as pure cup-product algebra:
let `c = j ∘ σ` with `π̂ ∘ σ = id` and `Z` acted on trivially. At stage `s = 2 * l + q + 2`,
if a class `x` on `W` pulls back along `j` to `lift ∪ e`, where `e = -P` for the stable
representative `P` of `p̂` and `lift = P^l ∪ π̂^* b`, then `x` restricts along `c` to
`-((σ^* p̂)^(l+1) ∪ b)`, with `σ^* p̂` and `b` taken at stage `s`. -/
theorem borelStage_centerRestriction_of_selfIntersection {D W Z : Type}
    [TopologicalSpace D] [MulAction ℂˣ D] [ContinuousSMul ℂˣ D]
    [TopologicalSpace W] [MulAction ℂˣ W] [ContinuousSMul ℂˣ W]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (j : C(D, W)) (hj : ∀ (t : ℂˣ) (y : D), j (t • y) = t • j y)
    (σ : C(Z, D)) (hσ : ∀ (t : ℂˣ) (z : Z), σ (t • z) = t • σ z)
    (c : C(Z, W)) (hc : ∀ (t : ℂˣ) (z : Z), c (t • z) = t • c z)
    (hcjσ : ∀ z, c z = j (σ z))
    (πhat : C(D, Z)) (hπ : ∀ (t : ℂˣ) (y : D), πhat (t • y) = t • πhat y)
    (htrivZ : ∀ (t : ℂˣ) (z : Z), t • z = z)
    (hπσ : ∀ z, πhat (σ z) = z)
    (pHat : borelCohomology (ModuleCat.of ℂ ℂ) D 2) (q l : ℕ)
    (b : (TopCat.of Z).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)
    (x : borelCohomology (ModuleCat.of ℂ ℂ) W (2 * l + q + 2))
    (lift : (borelApproximation D (2 * l + q + 2)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * l + q))
    (e : (borelApproximation D (2 * l + q + 2)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (hA : pull (borelApproximationMap j hj (2 * l + q + 2)) (2 * l + q + 2) x =
      (borelApproximation D (2 * l + q + 2)).singularCup ℂ (λ_ _).inv (λ_ _).hom
        (2 * l + q) 2 (2 * l + q + 2) rfl lift e)
    (he : e = -(borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 2 (2 * l + q + 2) (by omega)).symm
      pHat)
    (hlift : lift = (borelApproximation D (2 * l + q + 2)).singularCup ℂ (λ_ _).inv
        (λ_ _).hom (2 * l) q (2 * l + q) rfl
        ((singularCohomologyCupPower (borelApproximation D (2 * l + q + 2))
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 2 (2 * l + q + 2) (by omega)).symm
            pHat)).val l)
        (pull (borelApproximationMap πhat hπ (2 * l + q + 2) ≫
          finiteModelProjection Z htrivZ (2 * l + q + 2)) q b)) :
    (borelRestriction (ModuleCat.of ℂ ℂ) c hc (2 * l + q + 2)).hom x =
      -((borelApproximation Z (2 * l + q + 2)).singularCup ℂ (λ_ _).inv (λ_ _).hom
        (2 * (l + 1)) q (2 * l + q + 2) (by omega)
        ((singularCohomologyCupPower (borelApproximation Z (2 * l + q + 2))
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z 2 (2 * l + q + 2) (by omega)).symm
            ((borelRestriction (ModuleCat.of ℂ ℂ) σ hσ 2).hom pHat))).val (l + 1))
        (pull (finiteModelProjection Z htrivZ (2 * l + q + 2)) q b)) := by
  have hcomp_apply : ∀ {A B C : TopCat} (u : A ⟶ B) (v : B ⟶ C) (n : ℕ)
      (y : C.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n),
      pull u n (pull v n y) = pull (u ≫ v) n y := by
    intro A B C u v n y
    exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp u v n) y).symm
  have hpow : ∀ {A B : TopCat} (g : A ⟶ B)
      (P : B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) (m : ℕ),
      pull g (2 * m) ((singularCohomologyCupPower B P).val m) =
        (singularCohomologyCupPower A (pull g 2 P)).val m := by
    intro A B g P m
    induction m with
    | zero =>
      rw [(singularCohomologyCupPower B P).2.1,
        (singularCohomologyCupPower A (pull g 2 P)).2.1]
      exact TopCat.singularCohomologyMap_homologyπ_constSingularCocycle g ℂ (𝟙 _)
    | succ m ih =>
      rw [singularCohomologyCupPower_succ, singularCohomologyCupPower_succ]
      exact (TopCat.singularCup_naturality g ℂ (λ_ _).inv (λ_ _).hom (2 * m) 2
        (2 * (m + 1)) (by ring) _ _).symm.trans
        (congrArg (fun z => (A.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * m) 2
          (2 * (m + 1)) (by ring)) z (pull g 2 P)) ih)
  -- the centre map factors through `σ` at every stage
  have hcB : borelApproximationMap c hc (2 * l + q + 2) =
      borelApproximationMap σ hσ (2 * l + q + 2) ≫ borelApproximationMap j hj (2 * l + q + 2) := by
    ext y
    refine Quotient.inductionOn y fun ⟨v, z⟩ => ?_
    change borelApproximationMap c hc (2 * l + q + 2) (TauCeti.BalancedProduct.mk ℂˣ v z) =
      borelApproximationMap j hj (2 * l + q + 2)
        (borelApproximationMap σ hσ (2 * l + q + 2) (TauCeti.BalancedProduct.mk ℂˣ v z))
    rw [borelApproximationMap_mk, borelApproximationMap_mk, borelApproximationMap_mk,
      hcjσ]
  -- `π̂ ∘ σ = id` at every stage, after the projection to `Z`
  have hσπ : borelApproximationMap σ hσ (2 * l + q + 2) ≫
        (borelApproximationMap πhat hπ (2 * l + q + 2) ≫ finiteModelProjection Z htrivZ (2 * l + q + 2)) =
      finiteModelProjection Z htrivZ (2 * l + q + 2) := by
    ext y
    refine Quotient.inductionOn y fun ⟨v, z⟩ => ?_
    change finiteModelProjection Z htrivZ (2 * l + q + 2)
        (borelApproximationMap πhat hπ (2 * l + q + 2)
          (borelApproximationMap σ hσ (2 * l + q + 2) (TauCeti.BalancedProduct.mk ℂˣ v z))) =
      finiteModelProjection Z htrivZ (2 * l + q + 2) (TauCeti.BalancedProduct.mk ℂˣ v z)
    rw [borelApproximationMap_mk, borelApproximationMap_mk, hπσ]
  -- stable representatives commute with restriction along `σ`
  have hσinc : finiteModelInclusion Z 2 (2 * l + q + 2) (by omega) ≫ borelApproximationMap σ hσ (2 * l + q + 2) =
      borelApproximationMap σ hσ 2 ≫ finiteModelInclusion D 2 (2 * l + q + 2) (by omega) := by
    ext y
    refine Quotient.inductionOn y fun ⟨v, z⟩ => ?_
    change borelApproximationMap σ hσ (2 * l + q + 2)
        (finiteModelInclusion Z 2 (2 * l + q + 2) (by omega) (TauCeti.BalancedProduct.mk ℂˣ v z)) =
      finiteModelInclusion D 2 (2 * l + q + 2) (by omega)
        (borelApproximationMap σ hσ 2 (TauCeti.BalancedProduct.mk ℂˣ v z))
    rw [finiteModelInclusion_mk, borelApproximationMap_mk, borelApproximationMap_mk,
      finiteModelInclusion_mk]
  have hPσ : pull (borelApproximationMap σ hσ (2 * l + q + 2)) 2
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) D 2 (2 * l + q + 2) (by omega)).symm pHat) =
      (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z 2 (2 * l + q + 2) (by omega)).symm
        ((borelRestriction (ModuleCat.of ℂ ℂ) σ hσ 2).hom pHat) := by
    refine (LinearEquiv.eq_symm_apply _).2 ?_
    rw [borelStabilityEquiv_apply, hcomp_apply, hσinc,
      ← hcomp_apply, ← borelStabilityEquiv_apply, LinearEquiv.apply_symm_apply]
    rfl
  -- the cup-power algebra, with the result degree left free
  have hshift : ∀ (n : ℕ) (hn : 2 * (l + 1) + q = n)
      (p : (borelApproximation Z (2 * l + q + 2)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) 2)
      (φ : (borelApproximation Z (2 * l + q + 2)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) q),
      (borelApproximation Z (2 * l + q + 2)).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l + q) 2 n
          (by omega)
          ((borelApproximation Z (2 * l + q + 2)).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * l) q
            (2 * l + q) rfl ((singularCohomologyCupPower (borelApproximation Z (2 * l + q + 2)) p).val l)
            φ) (-p) =
        -(borelApproximation Z (2 * l + q + 2)).singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * (l + 1)) q n
          (by omega) ((singularCohomologyCupPower (borelApproximation Z (2 * l + q + 2)) p).val (l + 1))
          φ := by
    rintro n rfl p φ
    exact singularCohomologyCupPower_cup_neg (borelApproximation Z (2 * l + q + 2)) p q φ l
  change pull (borelApproximationMap c hc (2 * l + q + 2)) (2 * l + q + 2) x = _
  rw [hcB, ← hcomp_apply (borelApproximationMap σ hσ (2 * l + q + 2))
    (borelApproximationMap j hj (2 * l + q + 2)) (2 * l + q + 2) x, hA, ← TopCat.singularCup_naturality, hlift, he, map_neg, hPσ,
    ← TopCat.singularCup_naturality, hpow, hPσ, hcomp_apply, hσπ]
  exact hshift (2 * l + q + 2) (by omega) _ _

end HodgeAtoms
