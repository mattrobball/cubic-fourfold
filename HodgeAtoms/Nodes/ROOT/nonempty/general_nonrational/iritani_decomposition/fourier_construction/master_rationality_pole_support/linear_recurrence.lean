module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.correlator_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.clearing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.algebra
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Algebra.Module.Submodule.LinearMap

public section

open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

local notation "denominators" =>
  Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}

/-- A common recurrence for the correlators gives a fraction regular at λ = 0.
The finite index set records occurrences, allowing repeated roots. -/
theorem genusZeroFundamentalSolution_expansion_of_linear_recurrence
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {D I ι : Type*} [Zero D] [LinearOrder I]
    (d : D) (m : I →₀ ℕ) (K : Finset ι) (w : ι → ℂ) :
    let H := BorelCohomologyRing Y ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
    let P : Polynomial (Polynomial ℂ) :=
      ∏ t ∈ K, (Polynomial.X - Polynomial.C (Polynomial.C (w t) * Polynomial.X))
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (bulk : I → H) (odd : I → Bool)
      (cor : D → ℕ → List H → Module.Dual (Polynomial ℂ) H) (v : H) (vOdd : Bool),
      (∀ xs : List H, xs.length = m.toMultiset.toList.length + 1 →
        ∀ (b : H) (q : ℕ), P.sum (fun j c => c * cor d (q + j) xs b) = 0) →
      ∃ (s : ↥denominators) (p : BorelLoopCohomologyRing Y ℂ),
        s.val = ∏ t ∈ K, (MvPolynomial.X false - MvPolynomial.C (w t) * MvPolynomial.X true) ∧
        ¬ MvPolynomial.X true ∣ s.val ∧
        BorelLoopExpansionAtInfinity Y ℂ
          (Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] p)
          (fun i : ℤ =>
            if i = 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd d m 0
            else if i < 0 then genusZeroFundamentalSolution B bulk odd cor v vOdd d m (-i).toNat
            else 0) := by
  classical
  intro H
  let φ : Polynomial ℂ →+* H := (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ)).toRingHom
  let _ : Module (Polynomial ℂ) H := Module.compHom H φ
  intro P B bulk odd cor v vOdd h
  let s : MvPolynomial Bool ℂ :=
    ∏ t ∈ K, (MvPolynomial.X false - MvPolynomial.C (w t) * MvPolynomial.X true)
  have hs : s ∈ denominators :=
    Submonoid.prod_mem _ fun t _ => linearFactor_mem_denominators (w t)
  have hreg : ¬ MvPolynomial.X true ∣ s := not_X_true_dvd_prod K w
  have heq : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) s = P.map φ := by
    dsimp only [s, P]
    clear h hs hreg s P
    induction K using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.prod_empty, map_one, Polynomial.map_one]
    | insert t K ht ih =>
      rw [Finset.prod_insert ht, Finset.prod_insert ht, map_mul, Polynomial.map_mul,
        ih, mapped_linearFactor, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      simp [φ, map_mul]
  have hmonic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
  let a := genusZeroFundamentalSolution B bulk odd cor v vOdd d m
  let coeff : ℤ → H := fun i => if i = 0 then a 0 else if i < 0 then a (-i).toNat else 0
  have hpos (i : ℤ) (hi : 0 < i) : coeff i = 0 := by
    simp [coeff, hi.ne', not_lt.mpr hi.le]
  have hrec (i : ℤ) (hi : i < 0) :
      (P.map φ).sum (fun j c => c * coeff (i - (j : ℤ))) = 0 := by
    let q := (-i).toNat - 1
    have hv : P.sum (fun j c => c • a (q + j + 1)) = 0 := by
      apply B.injective
      rw [Polynomial.sum_def, map_sum, map_zero]
      apply LinearMap.ext
      intro b
      simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply]
      exact genusZeroFundamentalSolution_correlator_relation B bulk odd cor v vOdd d m
        P.support (fun j => q + j) P.coeff (fun _ => b) (fun xs hx => h xs hx b q)
    rw [Polynomial.sum_over_range P (f := fun j c => c • a (q + j + 1))
      (fun _ => zero_smul (Polynomial ℂ) _)] at hv
    rw [Polynomial.sum_over_range' _ (fun _ => zero_mul _) (P.natDegree + 1)
      (Nat.lt_succ_of_le Polynomial.natDegree_map_le)]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hv
    have hn : i - (j : ℤ) < 0 := by omega
    have hj : (-(i - (j : ℤ))).toNat = q + j + 1 := by dsimp [q]; omega
    simp only [Polynomial.coeff_map, coeff, ite_eq_right hn.ne, ite_eq_left hn, hj]
    rfl
  have hm : (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) s).Monic :=
    by rw [heq]; exact hmonic.map φ
  obtain ⟨p, hp⟩ := borelLoopExpansionAtInfinity_of_monic_denominator Y s hs hm coeff hpos
    (by rw [heq]; exact hrec)
  exact ⟨⟨s, hs⟩, p, rfl, hreg, hp⟩

end HodgeAtoms
