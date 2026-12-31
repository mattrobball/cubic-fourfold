module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.pullback
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api
import Mathlib.Algebra.Polynomial.Degree.Lemmas

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

local notation "A" => HomogeneousParameterLocalization ℂ
local notation "P" => Polynomial ℂ
local notation "M" => MvPolynomial Bool ℂ

/-- A test linear in the equivariant parameter passes through Laurent expansion.
The numerator and denominator are read in the same polynomial coordinates,
so that no multiplicativity of the test is needed. -/
theorem borelLoopExpansionAtInfinity_test {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (L : BorelCohomologyRing Y ℂ →ₗ[ℂ] BorelCohomologyRing PUnit ℂ)
    (linear : ∀ (c : P) x, L (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ) c * x) =
      Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) c * L x)
    (test : LocalizedBorelLoopCohomology Y ℂ → LocalizedBorelLoopCohomology PUnit ℂ)
    (agree : ∀ (s : A) (p : BorelLoopCohomologyRing Y ℂ),
      test (s ⊗ₜ[M] p) = s ⊗ₜ[M] borelLoopMap L p)
    {v : LocalizedBorelLoopCohomology Y ℂ} {a : ℤ → BorelCohomologyRing Y ℂ}
    (h : BorelLoopExpansionAtInfinity Y ℂ v a) :
    BorelLoopExpansionAtInfinity PUnit ℂ (test v) (fun i => L (a i)) := by
  obtain ⟨⟨N, hN⟩, s, p, -, hv, hp⟩ := (borelLoopExpansionAtInfinity_iff Y ℂ v a).mp h
  have hs : s.val ≠ 0 := by
    have hle : Submonoid.closure {q : M | q ≠ 0 ∧ ∃ n : ℕ, q.IsHomogeneous n} ≤
        nonZeroDivisors M :=
      Submonoid.closure_le.mpr fun _ hq => mem_nonZeroDivisors_of_ne_zero hq.1
    exact nonZeroDivisors.ne_zero (hle s.2)
  refine (borelLoopExpansionAtInfinity_iff PUnit ℂ _ _).mpr
    ⟨⟨N, fun i hi => by rw [hN i hi, map_zero]⟩, s, borelLoopMap L p,
      borelLoop_conv_eq_zero_of_trivial PUnit (fun _ _ => rfl) s.val hs, ?_, fun i => ?_⟩
  · rw [hv, agree]
  let φ : M →+* Polynomial P :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
      (fun t => if t then Polynomial.C Polynomial.X else Polynomial.X)
  have coords (X : Type) [TopologicalSpace X] [MulAction ℂˣ X] [ContinuousSMul ℂˣ X] :
      algebraMap M (BorelLoopCohomologyRing X ℂ) =
        (Polynomial.mapRingHom (Polynomial.aeval (R := ℂ) (borelLambda X ℂ)).toRingHom).comp φ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun t => ?_)
    · rw [borelLoopAlgebra_algebraMap_C]
      simp [φ]
    · cases t
      · rw [borelLoopAlgebra_algebraMap_X_false]
        simp [φ]
      · refine (borelLoopParamCenterHom_X_true X _).trans ?_
        simp [φ]
  have hi := congrArg L (hp i)
  rw [coords Y, RingHom.comp_apply, Polynomial.coe_mapRingHom,
    Polynomial.sum_over_range' _ (fun j => zero_mul _) ((φ s.val).natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le), map_sum] at hi
  rw [coords PUnit, RingHom.comp_apply, Polynomial.coe_mapRingHom,
    Polynomial.sum_over_range' _ (fun j => zero_mul _) ((φ s.val).natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (hi.trans ?_)
  · rw [Polynomial.coeff_map, Polynomial.coeff_map]
    exact (linear _ _).symm
  · split
    · exact (borelLoopMap_coeff L p _).symm
    · exact map_zero L

/-- Convert the expansion in the coefficient specification to the stable
last-mark pairing expansion used in the zero-end test. -/
theorem seidelPairingExpansion {Y : Type} [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {D J : Type} [Zero D] [LinearOrder J]
    (L : BorelCohomologyRing Y ℂ →ₗ[ℂ] BorelCohomologyRing PUnit ℂ)
    (test : LocalizedBorelLoopCohomology Y ℂ → LocalizedBorelLoopCohomology PUnit ℂ)
    (agree : ∀ (s : A) (p : BorelLoopCohomologyRing Y ℂ),
      test (s ⊗ₜ[M] p) = s ⊗ₜ[M] borelLoopMap L p) :
    let H := BorelCohomologyRing Y ℂ
    letI : Module P H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    let eval := Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
    ∀ (B : H ≃ₗ[P] Module.Dual P H) (b : H), (∀ x, L x = eval (B x b)) →
    ∀ (bulk : J → H) (odd : J → Bool) (cor : D → ℕ → List H → Module.Dual P H)
      (a : H) (aOdd : Bool) (d : D) (m : J →₀ ℕ), ¬ (d = 0 ∧ m = 0) →
    ∀ v, BorelLoopExpansionAtInfinity Y ℂ v (fun i => if i ≤ 0 then
      genusZeroFundamentalSolution B bulk odd cor a aOdd d m (-i).toNat else 0) →
    BorelLoopExpansionAtInfinity PUnit ℂ (test v) (fun i => if i < 0 then
      eval (B (genusZeroFundamentalSolution B bulk odd cor a aOdd d m
        ((-i - 1).toNat + 1)) b) else 0) := by
  classical
  intro H
  let _ : Module P H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  intro eval B b pairing bulk odd cor a aOdd d m stable v hv
  have linear (c : P) (x : H) :
      L (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ) c * x) = eval c * L x := by
    change L (c • x) = _
    rw [pairing, pairing, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul]
  have h := borelLoopExpansionAtInfinity_test L linear test agree hv
  suffices e : (fun i : ℤ => L (if i ≤ 0 then
      genusZeroFundamentalSolution B bulk odd cor a aOdd d m (-i).toNat else 0)) =
      (fun i : ℤ => if i < 0 then eval (B (genusZeroFundamentalSolution B bulk odd cor
        a aOdd d m ((-i - 1).toNat + 1)) b) else 0) by
    rw [← e]
    exact h
  funext i
  by_cases hi : i < 0
  · rw [ite_eq_left (by omega : i ≤ 0), ite_eq_left hi, pairing,
      show (-i).toNat = (-i - 1).toNat + 1 by omega]
  · rw [ite_eq_right hi]
    by_cases hz : i = 0
    · subst i
      simp only [le_refl, ite_true, neg_zero, Int.toNat_zero, genusZeroFundamentalSolution_zero,
        ite_eq_right stable, map_zero]
    · rw [ite_eq_right (by omega : ¬ i ≤ 0), map_zero]

end HodgeAtoms
