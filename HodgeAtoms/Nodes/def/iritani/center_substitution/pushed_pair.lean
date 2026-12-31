module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Polynomial.Coeff

public noncomputable section

open scoped Classical
open Polynomial

namespace HodgeAtoms

section

variable {G G' : Type*} [AddCommMonoid G] [AddCommMonoid G'] {T : TwistData G} {T' : TwistData G'}
    {D I H : Type*} [LinearOrder I] [Ring H] [Module ℂ H]
    [AddCommMonoid D] [Fintype I] {Hc : ℤ → Submodule ℂ H} {wt rk : G →+ ℤ} {wt' : G' →+ ℤ}
    {E : D → TwistSeries T} {E' : D → TwistSeries T'}
    {S : I → D × (I →₀ ℕ) → ℕ → H} {b : Module.Basis I ℂ H} {deg : I → ℤ} {wD : D → ℤ}

/-- Explicit version of `FactorPair.push`. The image of a pair `(τ, v)` under a change of exponents which preserves the weight and only
sends the exponent `0` to `0`: its value is the image of the value of the given pair. -/
theorem FactorPair.push_formula (h : SolutionData T Hc wt rk E S b deg wD) (Φ : TwistKernel T T')
    (hwt : ∀ p q, p ∈ T.K → Φ.ker p q ≠ 0 → wt p = wt' q)
    (hzero : ∀ p, p ∈ T.K → Φ.ker p 0 ≠ 0 → p = 0) (hE : ∀ d, Φ.hom (E d) = E' d)
    {c : ℂ} {τ : G → H} {v : G → H[X]} (hp : FactorPair T Hc wt c τ v) :
    let τ' : G' → H := fun q => if q ∈ T'.K ∧ T'.good q then ∑ p ∈ Φ.src q, Φ.ker p q • τ p else 0
    let v' : G' → H[X] := fun q =>
      if q ∈ T'.K ∧ T'.good q then ∑ p ∈ Φ.src q, Φ.ker p q • v p else 0
    FactorPair T' Hc wt' c τ' v' ∧ ∀ q, q ∈ T'.K → T'.good q → ∀ z : ℤ,
      familyValue T' E' S b τ' v' q z =
        ∑ p ∈ Φ.src q, Φ.ker p q • familyValue T E S b τ v p z := by
  intro τ' v'
  have h00 : (0 : G) ∈ T.K ∧ T.good 0 := ⟨T.K.zero_mem, T.good_zero⟩
  have h00' : (0 : G') ∈ T'.K ∧ T'.good 0 := ⟨T'.K.zero_mem, T'.good_zero⟩
  have hsum0 : ∀ {W : Type _} [AddCommMonoid W] [Module ℂ W] (F : G → W),
      (∀ p, ¬ (p ∈ T.K ∧ T.good p) → F p = 0) → ∑ p ∈ Φ.src 0, Φ.ker p 0 • F p = F 0 := by
    intro W _ _ F hF
    rw [Finset.sum_eq_single 0]
    · rw [Φ.ker_zero 0 h00'.1 h00'.2, ite_eq_left rfl, one_smul]
    · intro p _ hp0
      by_cases hk : Φ.ker p 0 = 0
      · rw [hk, zero_smul]
      by_cases hpK : p ∈ T.K ∧ T.good p
      · exact absurd (hzero p hpK.1 hk) hp0
      · rw [hF p hpK, smul_zero]
    · intro hn
      refine absurd (Φ.mem_src 0 0 h00.1 h00.2 h00'.1 h00'.2 ?_) hn
      rw [Φ.ker_zero 0 h00'.1 h00'.2, ite_eq_left rfl]
      exact one_ne_zero
  refine ⟨⟨fun q => ?_, fun q k => ?_, fun q hq => ite_eq_right hq,
    fun q hq => ite_eq_right hq, ?_, ?_⟩, fun q hqK hqg z => ?_⟩
  · by_cases hq : q ∈ T'.K ∧ T'.good q
    swap
    · rw [show τ' q = 0 from ite_eq_right hq]
      exact zero_mem _
    rw [show τ' q = ∑ p ∈ Φ.src q, Φ.ker p q • τ p from ite_eq_left hq]
    refine Submodule.sum_mem _ fun p _ => ?_
    by_cases hk : Φ.ker p q = 0
    · rw [hk, zero_smul]
      exact zero_mem _
    by_cases hpK : p ∈ T.K ∧ T.good p
    · have h1 := hp.tau_mem p
      rw [hwt p q hpK.1 hk] at h1
      exact Submodule.smul_mem _ _ h1
    · rw [hp.tau_supp p hpK, smul_zero]
      exact zero_mem _
  · by_cases hq : q ∈ T'.K ∧ T'.good q
    swap
    · rw [show v' q = 0 from ite_eq_right hq, coeff_zero]
      exact zero_mem _
    rw [show v' q = ∑ p ∈ Φ.src q, Φ.ker p q • v p from ite_eq_left hq, Polynomial.finsetSum_coeff]
    refine Submodule.sum_mem _ fun p _ => ?_
    rw [AddMonoidAlgebra.coeff_smul_apply]
    by_cases hk : Φ.ker p q = 0
    · rw [hk, zero_smul]
      exact zero_mem _
    by_cases hpK : p ∈ T.K ∧ T.good p
    · have h1 := hp.v_mem p k
      rw [hwt p q hpK.1 hk] at h1
      exact Submodule.smul_mem _ _ h1
    · rw [hp.v_supp p hpK, coeff_zero, smul_zero]
      exact zero_mem _
  · rw [show τ' 0 = _ from ite_eq_left h00', hsum0 τ hp.tau_supp, hp.tau_zero]
  · rw [show v' 0 = _ from ite_eq_left h00', hsum0 v hp.v_supp, hp.v_zero]
  · rw [familyValue_def]
    have h1 := twistValue_push Φ (h.twistFinite τ v hp.tau_zero) S z ⟨hqK, hqg⟩
    simp only [familyValue_def T E S b τ v]
    rw [← h1]
    congr 1
    · exact funext fun d => (hE d).symm
    · refine funext fun i => TwistSeries.ext_of_mem fun s h2 h3 => ?_
      rw [TwistSeries.ofFun_coeff, ite_eq_left ⟨h2, h3⟩, Φ.hom_coeff _ ⟨h2, h3⟩,
        show τ' s = _ from ite_eq_left ⟨h2, h3⟩, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, TwistSeries.ofFun_coeff]
      by_cases hpK : p ∈ T.K ∧ T.good p
      · rw [ite_eq_left hpK]
      · rw [ite_eq_right hpK, hp.tau_supp p hpK, map_zero, Finsupp.zero_apply]
    · refine funext fun k => funext fun t => TwistSeries.ext_of_mem fun s h2 h3 => ?_
      rw [TwistSeries.ofFun_coeff, ite_eq_left ⟨h2, h3⟩, Φ.hom_coeff _ ⟨h2, h3⟩,
        show v' s = _ from ite_eq_left ⟨h2, h3⟩, Polynomial.finsetSum_coeff, map_sum,
        Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [AddMonoidAlgebra.coeff_smul_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, TwistSeries.ofFun_coeff]
      by_cases hpK : p ∈ T.K ∧ T.good p
      · rw [ite_eq_left hpK]
      · rw [ite_eq_right hpK, hp.v_supp p hpK, coeff_zero, map_zero, Finsupp.zero_apply]

end

end HodgeAtoms
