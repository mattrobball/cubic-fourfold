module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«24dcf1cedeb63c28a74236e3».borel_poincare_pairing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.stage_push
import HodgeAtoms.Nodes.change.«f9c2b36de02e2b3dd7b0ea71».master_borel_pushforward_lambda.projective_restriction
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.param_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability

public section

open CategoryTheory AlgebraicTopology.Singular Manifold MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Hc(" X "," j ")" =>
  (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j)
local notation "pull(" f "," j ")" =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) f j)
local notation "cup(" X "," q "," a "," b ")" =>
  (TopCat.singularCup X ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom
    2 q (2 + q) rfl a b)

variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  (m : ℕ) [ChartedSpace (Fin m → ℂ) Y] [IsManifold 𝓘(ℂ, Fin m → ℂ) ω Y]
  (hY : BorelStageComplexManifolds Y m)

-- E3
theorem borelLambda_mul_of {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (k : ℕ) (a : borelCohomology (ModuleCat.of ℂ ℂ) Z k)
    (b : Hc(borelApproximation Z (2 + k), k))
    (hb : (pull(finiteModelInclusion Z k (2 + k) (by omega), k)).hom b = a) :
    borelLambda Z ℂ *
        DirectSum.of (fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)) k a =
      DirectSum.of (fun j : ℕ => (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)) (2 + k)
        ((borelApproximation Z (2 + k)).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
          (λ_ (ModuleCat.of ℂ ℂ)).hom 2 k (2 + k) rfl
          ((pull(TopCat.ofHom (finiteModelProjectiveProjection Z (2 + k)), 2)).hom
            (weightOneChernClass (2 + k))) b) := by
  have hb' : (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z k (2 + k) (by omega)).symm a = b := by
    rw [LinearEquiv.symm_apply_eq, borelStabilityEquiv_apply]
    exact hb.symm
  have hl := stabilitySymm_borelLambda_two (Z := Z) (n := 2 + k) (by omega)
  conv_lhs => rw [← of_borelLambda_two Z ℂ, DirectSum.of_mul_of]
  refine congrArg (DirectSum.of (fun j : ℕ =>
    (borelCohomology (ModuleCat.of ℂ ℂ) Z j : Type)) (2 + k)) ?_
  rw [borelCohomologyGRing_mul, borelCup_apply, hb']
  exact congrArg (fun z => (borelApproximation Z (2 + k)).singularCup ℂ
    (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom 2 k (2 + k) rfl z b) hl

-- E4
theorem proj_factor (n : ℕ) (z : Hc(TopCat.of (TauCeti.ComplexProjectiveSpace n), 2)) :
    (pull(TopCat.ofHom (finiteModelProjectiveProjection Y n), 2)).hom z =
      (pull(borelApproximationMap (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) n, 2)).hom
        ((pull(TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n), 2)).hom z) := by
  rw [pull_comp]
  congr 3
  ext x
  obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep x
  exact (finiteModelProjectiveProjection_mk_eq n v y PUnit.unit).trans
    (congrArg (finiteModelProjectiveProjection PUnit.{1} n) (borelApproximationMap_mk
      (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) n v y).symm)

-- E
theorem borelPushforwardToPoint_lambda_mul (x : BorelCohomologyRing Y ℂ) :
    EquivariantLoop.borelPushforwardToPoint m hY (borelLambda Y ℂ * x) =
      borelLambda PUnit.{1} ℂ * EquivariantLoop.borelPushforwardToPoint m hY x := by
  induction x using DirectSum.induction_on with
  | zero => rw [mul_zero, map_zero, mul_zero]
  | add x y hx hy => rw [mul_add, map_add, map_add, mul_add, hx, hy]
  | of k a =>
    obtain ⟨b, hb⟩ := (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y k (2 + k) (by omega)).surjective a
    rw [borelStabilityEquiv_apply] at hb
    rw [borelLambda_mul_of k a b hb]
    by_cases h1 : 2 + k < 2 * m
    · refine (borelPushforwardToPoint_of_eq_zero m hY _ h1 _).trans ?_
      rw [borelPushforwardToPoint_of_eq_zero m hY k (by omega), mul_zero]
    have hfac := fun t ht => congrArg (fun z => stagePush m hY (2 + k) (2 + k) t ht
      (cup(borelApproximation Y (2 + k), k, z, b)))
      (proj_factor (Y := Y) (2 + k) (weightOneChernClass (2 + k)))
    by_cases h2 : k < 2 * m
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (not_lt.mp h1)
      refine (borelPushforwardToPoint_of m hY (2 + k) t (by omega) _).trans ?_
      rw [borelPushforwardToPoint_of_eq_zero m hY k h2, mul_zero]
      refine (congrArg (fun z => DirectSum.of (fun j : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} j : Type)) t
          ((pull(finiteModelInclusion PUnit.{1} t (2 + k) (by omega), t)).hom z))
        ((hfac t (by omega)).trans (stagePush_cup_eq_zero m hY _ (by omega) (by omega) _ _))).trans ?_
      rw [map_zero]
      exact map_zero _
    · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (not_lt.mp h2)
      refine (borelPushforwardToPoint_of m hY (2 + k) (2 + t) (by omega) _).trans ?_
      have hb' : (pull(finiteModelInclusion PUnit.{1} t (2 + t) (by omega), t)).hom
          ((pull(finiteModelInclusion PUnit.{1} (2 + t) (2 + k) (by omega), t)).hom
            (stagePush m hY (2 + k) k t (by omega) b)) =
          (pull(finiteModelInclusion PUnit.{1} t k (by omega), t)).hom
            (stagePush m hY k k t (by omega) a) := by
        rw [pull_comp, finiteModelInclusion_trans,
          ← finiteModelInclusion_trans PUnit.{1} (show t ≤ k by omega) (show k ≤ 2 + k by omega),
          ← pull_comp, stagePush_inclusion m hY (show k ≤ 2 + k by omega) (by omega) (by omega)]
        exact congrArg (fun z => (pull(finiteModelInclusion PUnit.{1} t k (by omega), t)).hom
          (stagePush m hY k k t (by omega) z)) hb
      refine Eq.trans ?_ ((congrArg (borelLambda PUnit.{1} ℂ * ·)
        (borelPushforwardToPoint_of m hY k t (by omega) a)).trans
          (borelLambda_mul_of t _ _ hb')).symm
      refine congrArg (DirectSum.of (fun j : ℕ =>
        (borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} j : Type)) (2 + t)) ?_
      refine (congrArg (pull(finiteModelInclusion PUnit.{1} (2 + t) (2 + k) (by omega), 2 + t)).hom
        ((hfac (2 + t) (by omega)).trans
          (stagePush_projection m hY _ (by omega) (by omega) _ _))).trans ?_
      refine (TopCat.singularCup_naturality _ ℂ _ _ 2 t (2 + t) rfl _ _).symm.trans ?_
      refine congrArg (fun z => cup(borelApproximation PUnit.{1} (2 + t), t, z, _)) ?_
      refine (pull_comp _ _ 2 _).trans ?_
      refine (congrArg (fun f => (pull(f, 2)).hom (weightOneChernClass (2 + k)))
        (finiteModelInclusion_proj (Z := PUnit.{1}) (show 2 + t ≤ 2 + k by omega))).trans ?_
      refine (pull_comp _ _ 2 _).symm.trans ?_
      exact congrArg _ (weightOneChernClass_cpIncl (show 2 + t ≤ 2 + k by omega))

end HodgeAtoms
