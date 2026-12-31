module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.tensor_component
import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage_kunneth
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_surj
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.loop_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_restriction_basis

public noncomputable section
open CategoryTheory
namespace HodgeAtoms

variable (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z] (s : ℕ)

/-- The parameter at stage s is pulled back from projective s-space. -/
theorem borelStageRestriction_lambda_nil :
    borelStageRestriction Z s (borelLambda Z ℂ ^ (s+1)) = 0 := by
  have pow (k : ℕ) : borelStageRestriction Z s (borelLambda Z ℂ ^ (k+1)) =
      (borelStageRestriction Z s (borelLambda Z ℂ)) ^ (k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ _ (k+1), borelStageRestriction_mul, ih, ← pow_succ]
  rw [pow, borelStageRestriction_borelLambda]
  let f := TopCat.ofHom (finiteModelProjectiveProjection Z s)
  have h := pow_of_two_cupPower (X := borelApproximation Z s)
    ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) f 2).hom (weightOneChernClass s)) (s+1)
  rw [← cupPower_map f (weightOneChernClass s), weightOneChernClass_cupPower_eq_zero
    (Nat.lt_succ_self s), map_zero, map_zero] at h
  exact h

/-- In the stable range every finite-stage class lifts in its degree. -/
theorem borelStageComponent_bijective (j : ℕ) (hj : j ≤ 2*s) :
    Function.Bijective (borelStageComponent Z s j) := by
  by_cases h : s ≤ j
  · rw [borelStageComponent_of_le h]
    exact finiteBorelCohomologyStability Z s j j h hj
  · rw [borelStageComponent_of_lt h]
    exact LinearEquiv.bijective _

variable {A : Type} [TopologicalSpace A] (e : A ≃ₜ borelApproximation Z s)
local notation "HA" => (fun i => (TopCat.singularCohomology
  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (TopCat.of A) i : Type))
local notation "Rₛ" => (LinearMap.comp
  (AlgHom.toLinearMap (ordinaryCohomologyPullback ℂ (Homeomorph.toContinuousMap e)))
  (borelStageRestriction Z s))

/-- Degreewise formula for restriction in a homeomorphic model of a finite stage. -/
theorem borelStage_model_of (j : ℕ) (x : borelRingFamily Z j) :
    Rₛ (DirectSum.of (borelRingFamily Z) j x) =
      DirectSum.of HA j ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom e.toContinuousMap) j).hom
          (borelStageComponent Z s j x)) := by
  rw [LinearMap.comp_apply, ← DirectSum.lof_eq_of ℂ, borelStageRestriction_of]
  exact Stack.ordinaryCohomologyPullback_lof ℂ (TopCat.ofHom e.toContinuousMap) j
    (borelStageComponent Z s j x)

/-- Stability and nondegeneracy on the image imply surjectivity on a finite stage. -/
theorem borelStage_model_surjective
    (B : DirectSum ℕ HA ≃ₗ[ℂ] Module.Dual ℂ (DirectSum ℕ HA))
    (n : ℕ) (hn : n ≤ 4*s)
    (hp : ∀ i j, i + j ≠ n → ∀ x y, B (DirectSum.of HA i x) (DirectSum.of HA j y) = 0)
    (hr : ∀ x, (∀ y, B (Rₛ x) (Rₛ y) = 0) → Rₛ x = 0) :
    Function.Surjective Rₛ := by
  apply LinearMap.range_eq_top.mp
  apply graded_subspace_eq_top_of_pairing B _ n hp
  · rintro _ ⟨z,rfl⟩ i
    induction z using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, DirectSum.add_apply, map_add]
      exact Submodule.add_mem _ ha hb
    | of j x =>
      rw [borelStage_model_of]
      by_cases h : i = j
      · subst j
        rw [DirectSum.of_eq_same]
        exact ⟨DirectSum.of (borelRingFamily Z) i x, borelStage_model_of Z s e i x⟩
      · rw [DirectSum.of_eq_of_ne _ _ _ h, map_zero]
        exact Submodule.zero_mem _
  · intro i hi x
    have h := singularCohomologyMap_homeomorph_symm_apply e i x
    obtain ⟨y,hy⟩ := (borelStageComponent_bijective Z s i (by omega)).2
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom e.symm.toContinuousMap) i).hom x)
    refine ⟨DirectSum.of (borelRingFamily Z) i y, ?_⟩
    rw [borelStage_model_of, hy]
    exact congrArg (DirectSum.of HA i) h
  · rintro _ ⟨x,rfl⟩ h
    exact hr x fun y => h _ ⟨y,rfl⟩

/-- A homogeneous polynomial basis descends, with the indicated degree shifts,
to a complex basis of the stage whenever the two pairings compare. -/
theorem borelStage_model_basis
    (B : DirectSum ℕ HA ≃ₗ[ℂ] Module.Dual ℂ (DirectSum ℕ HA))
    (n : ℕ) (hn : n ≤ 4*s)
    (hp : ∀ i j, i + j ≠ n → ∀ x y, B (DirectSum.of HA i x) (DirectSum.of HA j y) = 0)
    (c : ℂ) (hc : c ≠ 0) (L : ℕ) :
    let H := BorelCohomologyRing Z ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H
      (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)).toRingHom
    ∀ (BW : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (_hP : ∀ x y, B (Rₛ x) (Rₛ y) = c * (BW x y).coeff s)
      (b : Module.Basis (Fin (L+1)) (Polynomial ℂ) H)
      (deg : Fin (L+1) → ℕ) (_ : ∀ i j, j ≠ deg i → (b i) j = 0),
      Function.Surjective Rₛ ∧
      (∀ (z : ℂ) (x : H), Rₛ (Polynomial.C z • x) = z • Rₛ x) ∧
      (∀ x : H, Rₛ ((Polynomial.X ^ (s+1) : Polynomial ℂ) • x) = 0) ∧
      ∃ bs : Module.Basis (Fin ((s+1)*(L+1))) ℂ (DirectSum ℕ HA),
        ∀ (k : Fin (s+1)) (i : Fin (L+1)),
          bs (finProdFinEquiv (k,i)) = Rₛ ((Polynomial.X ^ k.val : Polynomial ℂ) • b i) ∧
          ∃ y, bs (finProdFinEquiv (k,i)) = DirectSum.of HA (deg i + 2*k.val) y := by
  intro H
  let : Module (Polynomial ℂ) H := Module.compHom H
    (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)).toRingHom
  intro BW hP b deg hdeg
  have hpow (k : ℕ) (x : H) :
      (Polynomial.X ^ k : Polynomial ℂ) • x = borelLambda Z ℂ ^ k * x := by
    change Polynomial.aeval (R := ℂ) (borelLambda Z ℂ) (Polynomial.X ^ k) * x = _
    rw [map_pow, Polynomial.aeval_X]
  have hC (z : ℂ) (x : H) : Rₛ (Polynomial.C z • x) = z • Rₛ x := by
    change Rₛ (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ) (Polynomial.C z) * x) = _
    rw [Polynomial.aeval_C, ← Algebra.smul_def, map_smul]
  have hnil (x : H) : Rₛ ((Polynomial.X ^ (s+1) : Polynomial ℂ) • x) = 0 := by
    rw [hpow, LinearMap.comp_apply, borelStageRestriction_mul,
      borelStageRestriction_lambda_nil, zero_mul, map_zero]
  have hsurj := borelStage_model_surjective Z s e B n hn hp
    (borel_restriction_radical BW B (Rₛ).toAddMonoidHom hnil c hc hP b)
  obtain ⟨bs,hbs⟩ := borel_restriction_basis BW B (Rₛ).toAddMonoidHom hsurj hC hnil c hc hP b
  refine ⟨hsurj,hC,hnil,bs,fun k i => ⟨hbs k i, ?_⟩⟩
  obtain ⟨v,hv⟩ := borelLambda_pow_mul_component Z (b i) (deg i) (hdeg i) k.val
  have hi : bs (finProdFinEquiv (k,i)) =
      Rₛ ((Polynomial.X ^ k.val : Polynomial ℂ) • b i) := hbs k i
  rw [hi, hpow, hv, borelStage_model_of]
  exact ⟨_, rfl⟩

end HodgeAtoms
