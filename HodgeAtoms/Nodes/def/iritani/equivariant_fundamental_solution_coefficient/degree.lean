module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity_apply
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading.api
import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api

import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.constant_loops_span

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj TensorProduct

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- A linear map over the localized parameters that shifts the degree of constant loops of pure
Borel classes by `δ` shifts every degree by `δ`. -/
theorem localizedBorelLoopDegree_map_of_constant (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y]
    (K : LocalizedBorelLoopCohomology Y ℂ →ₗ[HomogeneousParameterLocalization ℂ]
      LocalizedBorelLoopCohomology Y ℂ) (δ : ℤ)
    (hK : ∀ (a : BorelCohomologyRing Y ℂ) (n : ℕ), (∀ q ≠ n, a q = 0) →
      K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a) ∈
        localizedBorelLoopDegree Y ℂ ((n : ℤ) + δ))
    (w : ℤ) (v : LocalizedBorelLoopCohomology Y ℂ) (hv : v ∈ localizedBorelLoopDegree Y ℂ w) :
    K v ∈ localizedBorelLoopDegree Y ℂ (w + δ) := by
  classical
  haveI : IsScalarTower (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
      (LocalizedBorelLoopCohomology Y ℂ) :=
    inferInstanceAs (IsScalarTower (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
      (HomogeneousParameterLocalization ℂ ⊗[MvPolynomial Bool ℂ] BorelLoopCohomologyRing Y ℂ))
  have hloop : ∀ (p : BorelLoopCohomologyRing Y ℂ) (n : ℕ), p ∈ borelLoopGrading Y n →
      K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p) ∈
        localizedBorelLoopDegree Y ℂ ((n : ℤ) + δ) := by
    intro p n hp
    rw [mem_borelLoopGrading_iff] at hp
    rw [one_tmul_eq_sum_smul_constant, map_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    have hle : 2 * i ≤ n := by
      by_contra h
      refine (Polynomial.mem_support_iff.mp hi) (DFinsupp.ext fun k => ?_)
      exact hp i k (by omega)
    rw [map_smul]
    have h1 := localizedBorelLoopDegree_algebraMap_smul Y (MvPolynomial.X false ^ i) i
      (by simpa using (MvPolynomial.isHomogeneous_X ℂ false).pow i) _ _
      (hK (p.coeff i) (n - 2 * i) fun q hq => hp i q (by omega))
    have h2 : ((n - 2 * i : ℕ) : ℤ) + δ + 2 * (i : ℤ) = (n : ℤ) + δ := by
      push_cast [Nat.cast_sub hle]
      ring
    rwa [h2] at h1
  rw [localizedBorelLoopDegree_eq_span] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, s, m, hp, hs, rfl, rfl⟩ := hx
    have h1 : (Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p : LocalizedBorelLoopCohomology Y ℂ) =
        (Localization.mk 1 s : HomogeneousParameterLocalization ℂ) •
          ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p :
            LocalizedBorelLoopCohomology Y ℂ) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul]
    have h2 := localizedBorelLoopDegree_mk_smul Y s m hs _ _ (hloop p n hp)
    have h3 : (n : ℤ) + δ - 2 * (m : ℤ) = (n : ℤ) - 2 * (m : ℤ) + δ := by ring
    rwa [h3] at h2
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h1 : c • x = (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (MvPolynomial.C c)) • x := by
      rw [IsScalarTower.algebraMap_smul, ← MvPolynomial.algebraMap_eq, algebraMap_smul]
    rw [h1, map_smul, IsScalarTower.algebraMap_smul, ← MvPolynomial.algebraMap_eq,
      algebraMap_smul]
    exact Submodule.smul_mem _ c hx

variable (Y : SmoothProjectiveComplexVariety)
  [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
  (action : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
    ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶ (T).X) (x : (ComplexPoint Y.over)),
      (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)

variable {J : Type} [LinearOrder J] (degree : J → ℕ)
  (bulk : J → (BorelCohomologyRing (ComplexPoint Y.over) ℂ))
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
  (d : (effectiveNumericalCurveClasses Y.structureMap)) (m : J →₀ ℕ)

/-- The coefficient of `Q^d θ^m` of the fundamental solution lowers the degree by the degree of
`Q^d θ^m`: the fundamental solution preserves the total degree. -/
theorem equivariantFundamentalSolutionCoefficient_mem_degree (w : ℤ)
    (v : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ)
    (hv : v ∈ localizedBorelLoopDegree (ComplexPoint Y.over) ℂ w) :
    equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk d m v ∈
      localizedBorelLoopDegree (ComplexPoint Y.over) ℂ (w + (-novikovCurveDegree Y d -
        m.sum fun i c => (c : ℤ) * (2 - (degree i : ℤ)))) := by
  classical
  refine localizedBorelLoopDegree_map_of_constant (ComplexPoint Y.over) _ _ (fun a n ha => ?_) w v hv
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  obtain ⟨⟨B, cor, hin⟩, hall⟩ :=
    (equivariantFundamentalSolutionCoefficientSpec_def Y degree bulk d m _).1
      (equivariantFundamentalSolutionCoefficient_atInfinity Y action degree bulk hbulk d m)
  refine localizedBorelLoopDegree_of_expansionAtInfinity _ _ _ _ (hall B cor hin a n ha)
    fun i k hk => ?_
  by_cases hi : i ≤ 0
  swap
  · rw [if_neg hi] at hk
    exact absurd rfl hk
  rw [if_pos hi] at hk
  obtain ⟨j, hj⟩ : ∃ j : ℕ, (-i).toNat = j := ⟨_, rfl⟩
  rw [hj] at hk
  cases j with
  | zero =>
    have hi0 : i = 0 := by omega
    rw [genusZeroFundamentalSolution_zero] at hk
    by_cases h0 : d = 0 ∧ m = 0
    · rw [if_pos h0] at hk
      have hkn : k = n := by_contra fun h => hk (ha k h)
      rw [h0.1, h0.2, hi0, hkn, map_zero, Finsupp.sum_zero_index]
      ring
    · rw [if_neg h0] at hk
      exact absurd rfl hk
  | succ j =>
    have h := genusZeroFundamentalSolution_coeff_eq_of_ne Y degree bulk hbulk d m B cor hin.1
      (fun k xs b => hin.2 d k xs b) a n ha j k hk
    have hij : i = -((j + 1 : ℕ) : ℤ) := by omega
    rw [h, hij]
    ring

/-- The constant coefficient of the fundamental solution is the identity. -/
theorem equivariantFundamentalSolutionCoefficient_zero_zero :
    equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk 0 0 = LinearMap.id := by
  classical
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  obtain ⟨⟨B, cor, hin⟩, hall⟩ :=
    (equivariantFundamentalSolutionCoefficientSpec_def Y degree bulk 0 0 _).1
      (equivariantFundamentalSolutionCoefficient_atInfinity Y action degree bulk hbulk 0 0)
  have hpure : ∀ (a : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (n : ℕ), (∀ q ≠ n, a q = 0) →
      equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk 0 0
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a) =
      ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a) := by
    intro a n ha
    refine borelLoopExpansionAtInfinity_eq_of_same _ ℂ (hall B cor hin a n ha) ?_
    have h := borelPolynomialExpansionAtInfinity (ComplexPoint Y.over) ℂ (Polynomial.C a)
    refine Eq.mp (congrArg _ (funext fun i => ?_)) h
    rcases lt_trichotomy i 0 with hi | hi | hi
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (-i).toNat = j + 1 := ⟨(-i).toNat - 1, by omega⟩
      rw [if_neg (by omega), if_pos hi.le, hj, genusZeroFundamentalSolution_succ,
        if_pos ⟨rfl, rfl⟩]
    · subst hi
      rw [if_pos le_rfl, if_pos le_rfl, Int.toNat_zero, neg_zero, Int.toNat_zero,
        genusZeroFundamentalSolution_zero, if_pos ⟨rfl, rfl⟩, Polynomial.coeff_C_zero]
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, i.toNat = j + 1 := ⟨i.toNat - 1, by omega⟩
      rw [if_pos hi.le, if_neg (by omega), hj, Polynomial.coeff_C_succ]
  have hconst : ∀ a : BorelCohomologyRing (ComplexPoint Y.over) ℂ,
      equivariantFundamentalSolutionCoefficient Y action degree bulk hbulk 0 0
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a) =
      ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a) := by
    intro a
    induction a using DirectSum.induction_on with
    | zero => rw [Polynomial.C_0, TensorProduct.tmul_zero, map_zero]
    | of n x => exact hpure _ n fun q hq => DirectSum.of_eq_of_ne _ _ _ hq
    | add x y hx hy => rw [Polynomial.C_add, TensorProduct.tmul_add, map_add, hx, hy]
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.id_apply]
  induction v using TensorProduct.induction_on with
  | zero => rw [map_zero]
  | add x y hx hy => rw [map_add, hx, hy]
  | tmul s p =>
    have h1 : (s ⊗ₜ[MvPolynomial Bool ℂ] p : LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) =
        s • ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p :
          LocalizedBorelLoopCohomology (ComplexPoint Y.over) ℂ) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul]
    congr 1
    rw [one_tmul_eq_sum_smul_constant, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hconst]

end HodgeAtoms
