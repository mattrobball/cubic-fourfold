module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_expansion_at_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_expansion_at_zero.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eulerLoopCoeff_ext_of_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open scoped TensorProduct BigOperators

namespace HodgeAtoms

open QRR

/-- At any stage `n`, only finitely many pairs `(d, m)` satisfy the energy cutoff, total bulk
degree bound `m.degree ≤ n`, and position bound `pos j ≤ n` on the support of `m`. -/
theorem bigJFixed_surviving_pairs_finite {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (ω : Γ → ℝ) (pos : J → ℕ)
    (hω : ∀ B : ℝ, {d : Γ | ω d ≤ B}.Finite)
    (hpos : ∀ n, {j : J | pos j ≤ n}.Finite) (n : ℕ) :
    {p : Γ × (J →₀ ℕ) |
      ω p.1 < ((n + 1 : ℕ) : ℝ) ∧ p.2.degree ≤ n ∧ ∀ j, p.2 j ≠ 0 → pos j ≤ n}.Finite := by
  classical
  have hD : {d : Γ | ω d < ((n + 1 : ℕ) : ℝ)}.Finite :=
    (hω ((n + 1 : ℕ) : ℝ)).subset fun d (hd : ω d < ((n + 1 : ℕ) : ℝ)) =>
      show ω d ≤ ((n + 1 : ℕ) : ℝ) from le_of_lt hd
  have hM : {m : J →₀ ℕ | m.degree ≤ n ∧ ∀ j, m j ≠ 0 → pos j ≤ n}.Finite := by
    let P : Finset J := (hpos n).toFinset
    let S : Set (J →₀ ℕ) := {m : J →₀ ℕ | m.degree ≤ n ∧ ∀ j, m j ≠ 0 → pos j ≤ n}
    let φ : S → (P → Fin (n + 1)) := fun m j =>
      ⟨m.1 j.1, Nat.lt_succ_of_le (by
        by_cases h0 : m.1 j.1 = 0
        · rw [h0]; exact Nat.zero_le n
        · have hle : m.1 j.1 ≤ m.1.degree := by
            rw [Finsupp.degree_apply]
            exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr h0)
          exact le_trans hle m.2.1)⟩
    have hφ_inj : Function.Injective φ := by
      intro m₁ m₂ h
      apply Subtype.ext
      ext j
      by_cases hj : pos j ≤ n
      · have hjP : j ∈ P := (hpos n).mem_toFinset.mpr hj
        exact congrArg Fin.val (congrFun h ⟨j, hjP⟩)
      · have h1 : m₁.1 j = 0 := by
          by_contra hne
          exact hj (m₁.2.2 j hne)
        have h2 : m₂.1 j = 0 := by
          by_contra hne
          exact hj (m₂.2.2 j hne)
        rw [h1, h2]
    exact Set.finite_coe_iff.mp (Finite.of_injective φ hφ_inj)
  refine (hD.prod hM).subset ?_
  intro p hp
  exact ⟨hp.1, hp.2.1, hp.2.2⟩

/-- Given a finite cohomology basis, finite energy/position sublevels, and inverse-lambda
expansions `e d m` whose `z`-exponents are bounded below with finite `λ`-support at each
`z`-exponent, there exists a compatible sequence of Euler loop stages `f` realizing `e`. -/
theorem bigJFixed_stage_exists {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ H)
    (hω : ∀ B : ℝ, {d : Γ | ω d ≤ B}.Finite)
    (hpos : ∀ n, {j : J | pos j ≤ n}.Finite)
    (e : Γ → (J →₀ ℕ) → LaurentSeries (LaurentPolynomial H))
    (hlow : ∀ d m, ∃ K : ℤ, ∀ a k : ℤ, k < K → ((e d m).coeff (-a)).coeff k = 0)
    (hfin : ∀ d m (k : ℤ), {a : ℤ | ((e d m).coeff (-a)).coeff k ≠ 0}.Finite) :
    ∃ f : ∀ n, EulerLoopStage ω degx pos H n,
      HasInverseLambdaStageCoefficients ω degx pos e f := by
  classical
  let S : ℕ → Finset (Γ × (J →₀ ℕ)) :=
    fun n => (bigJFixed_surviving_pairs_finite ω pos hω hpos n).toFinset
  have hmon_zero : ∀ (n : ℕ) (p : Γ × (J →₀ ℕ)), p ∉ S n →
      eulerStageMonomial ω degx pos n p.1 p.2 = 0 := by
    intro n p hp
    apply eulerStageMonomial_eq_zero_of_not
    intro h
    apply hp
    exact (bigJFixed_surviving_pairs_finite ω pos hω hpos n).mem_toFinset.mpr
      ⟨h.1, h.2.1, fun j hmj => (h.2.2 j hmj).1⟩
  let Kof : Γ → (J →₀ ℕ) → ℤ := fun d m => (hlow d m).choose
  have hKof : ∀ d m (a k : ℤ), k < Kof d m → ((e d m).coeff (-a)).coeff k = 0 :=
    fun d m => (hlow d m).choose_spec
  let Kn : ℕ → ℤ := fun n => -(∑ p ∈ S n, ((Kof p.1 p.2).natAbs : ℤ))
  have hKn_le : ∀ n, ∀ p ∈ S n, Kn n ≤ Kof p.1 p.2 := by
    intro n p hp
    have hsum : ((Kof p.1 p.2).natAbs : ℤ) ≤ ∑ q ∈ S n, ((Kof q.1 q.2).natAbs : ℤ) :=
      Finset.single_le_sum (fun q _ => Int.natCast_nonneg _) hp
    have habs : -((Kof p.1 p.2).natAbs : ℤ) ≤ Kof p.1 p.2 := by
      rw [Int.natCast_natAbs]
      exact neg_abs_le _
    dsimp only [Kn]
    omega
  let coeffFun : ∀ n, Fin N → ℤ → EulerStage ω degx pos n := fun n r k =>
    ∑ p ∈ S n, ∑ᶠ a : ℤ,
      (b.repr (((e p.1 p.2).coeff (-a)).coeff k) r) •
        (eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a))
  have hcoeff_bdd : ∀ n r, BddBelow (Function.support (coeffFun n r)) := by
    intro n r
    refine ⟨Kn n, fun k hk => ?_⟩
    by_contra hlt
    have hklt : k < Kn n := lt_of_not_ge hlt
    apply hk
    dsimp only [coeffFun]
    refine Finset.sum_eq_zero fun p hp => ?_
    refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
    have hz : ((e p.1 p.2).coeff (-a)).coeff k = 0 :=
      hKof p.1 p.2 a k (lt_of_lt_of_le hklt (hKn_le n p hp))
    rw [hz, map_zero, Finsupp.zero_apply, zero_smul]
  let L : ∀ n, Fin N → LaurentSeries (EulerStage ω degx pos n) :=
    fun n r => ⟨coeffFun n r, (hcoeff_bdd n r).isWF.isPWO⟩
  let f : ∀ n, EulerLoopStage ω degx pos H n := fun n => ∑ r : Fin N, L n r ⊗ₜ[ℂ] b r
  have hcoeff_eq : ∀ (n : ℕ) (k : ℤ),
      eulerLoopCoeff ω degx pos H n k (f n) =
        ∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
          (eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
              ((e p.1 p.2).coeff (-a)).coeff k := by
    intro n k
    have hstep1 : eulerLoopCoeff ω degx pos H n k (f n) =
        ∑ r : Fin N, coeffFun n r k ⊗ₜ[ℂ] b r := by
      dsimp only [f]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [eulerLoopCoeff_def, LinearMap.rTensor_tmul]
      rfl
    rw [hstep1]
    have hstep2 : (∑ r : Fin N, coeffFun n r k ⊗ₜ[ℂ] b r) =
        ∑ p ∈ S n, ∑ᶠ a : ℤ,
          (eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
              ((e p.1 p.2).coeff (-a)).coeff k := by
      calc (∑ r : Fin N, coeffFun n r k ⊗ₜ[ℂ] b r)
          = ∑ r : Fin N, ∑ p ∈ S n,
              (∑ᶠ a : ℤ, (b.repr (((e p.1 p.2).coeff (-a)).coeff k) r) •
                (eulerStageMonomial ω degx pos n p.1 p.2 *
                  laurentToEulerStage ω degx pos n (LaurentPolynomial.T a))) ⊗ₜ[ℂ] b r := by
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp only [coeffFun]
            rw [TensorProduct.sum_tmul]
        _ = ∑ p ∈ S n, ∑ r : Fin N,
              (∑ᶠ a : ℤ, (b.repr (((e p.1 p.2).coeff (-a)).coeff k) r) •
                (eulerStageMonomial ω degx pos n p.1 p.2 *
                  laurentToEulerStage ω degx pos n (LaurentPolynomial.T a))) ⊗ₜ[ℂ] b r :=
            Finset.sum_comm
        _ = ∑ p ∈ S n, ∑ᶠ a : ℤ,
              (eulerStageMonomial ω degx pos n p.1 p.2 *
                laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
                  ((e p.1 p.2).coeff (-a)).coeff k := by
            refine Finset.sum_congr rfl fun p _ => ?_
            let Apk : Finset ℤ := (hfin p.1 p.2 k).toFinset
            have hA_lhs : ∀ r : Fin N,
                (∑ᶠ a : ℤ, (b.repr (((e p.1 p.2).coeff (-a)).coeff k) r) •
                  (eulerStageMonomial ω degx pos n p.1 p.2 *
                    laurentToEulerStage ω degx pos n (LaurentPolynomial.T a))) =
                ∑ a ∈ Apk, (b.repr (((e p.1 p.2).coeff (-a)).coeff k) r) •
                  (eulerStageMonomial ω degx pos n p.1 p.2 *
                    laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) := by
              intro r
              refine finsum_eq_sum_of_support_subset _ ?_
              intro a ha
              rw [Finset.mem_coe]
              refine (hfin p.1 p.2 k).mem_toFinset.mpr ?_
              intro hz
              apply ha
              dsimp only
              rw [hz, map_zero, Finsupp.zero_apply, zero_smul]
            have hA_rhs : (∑ᶠ a : ℤ,
                (eulerStageMonomial ω degx pos n p.1 p.2 *
                  laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
                    ((e p.1 p.2).coeff (-a)).coeff k) =
                ∑ a ∈ Apk,
                  (eulerStageMonomial ω degx pos n p.1 p.2 *
                    laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
                      ((e p.1 p.2).coeff (-a)).coeff k := by
              refine finsum_eq_sum_of_support_subset _ ?_
              intro a ha
              rw [Finset.mem_coe]
              refine (hfin p.1 p.2 k).mem_toFinset.mpr ?_
              intro hz
              apply ha
              dsimp only
              rw [hz, TensorProduct.tmul_zero]
            rw [hA_rhs]
            calc (∑ r : Fin N,
                    (∑ᶠ a : ℤ, (b.repr (((e p.1 p.2).coeff (-a)).coeff k) r) •
                      (eulerStageMonomial ω degx pos n p.1 p.2 *
                        laurentToEulerStage ω degx pos n (LaurentPolynomial.T a))) ⊗ₜ[ℂ] b r)
                = ∑ r : Fin N, ∑ a ∈ Apk,
                    ((b.repr (((e p.1 p.2).coeff (-a)).coeff k) r) •
                      (eulerStageMonomial ω degx pos n p.1 p.2 *
                        laurentToEulerStage ω degx pos n (LaurentPolynomial.T a))) ⊗ₜ[ℂ] b r := by
                  refine Finset.sum_congr rfl fun r _ => ?_
                  rw [hA_lhs r, TensorProduct.sum_tmul]
              _ = ∑ a ∈ Apk, ∑ r : Fin N,
                    (eulerStageMonomial ω degx pos n p.1 p.2 *
                      laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
                        ((b.repr (((e p.1 p.2).coeff (-a)).coeff k) r) • b r) := by
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => ?_
                  rw [TensorProduct.smul_tmul]
              _ = ∑ a ∈ Apk,
                    (eulerStageMonomial ω degx pos n p.1 p.2 *
                      laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
                        ((e p.1 p.2).coeff (-a)).coeff k := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [← TensorProduct.tmul_sum, b.sum_repr]
    rw [hstep2]
    symm
    refine finsum_eq_sum_of_support_subset _ ?_
    intro p hp
    rw [Finset.mem_coe]
    by_contra hnot
    apply hp
    refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
    rw [hmon_zero n p hnot, zero_mul, TensorProduct.zero_tmul]
  have htrans : ∀ n, eulerLoopTransition ω degx pos H n (f (n + 1)) = f n := by
    intro n
    apply eulerLoopCoeff_ext_of_basis ω degx pos b n
    intro k
    have hcomm : ∀ x : EulerLoopStage ω degx pos H (n + 1),
        eulerLoopCoeff ω degx pos H n k (eulerLoopTransition ω degx pos H n x) =
          LinearMap.rTensor H (eulerStageTransition ω degx pos n).toLinearMap
            (eulerLoopCoeff ω degx pos H (n + 1) k x) := by
      intro x
      induction x using TensorProduct.inductionOn with
      | tmul s h =>
        rw [eulerLoopTransition_def, TensorProduct.map_tmul, eulerLaurentTransition_apply,
          LinearMap.id_apply, eulerLoopCoeff_def, eulerLoopCoeff_def,
          LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
        rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [hcomm, hcoeff_eq (n + 1) k, hcoeff_eq n k]
    have hS_sub : S n ⊆ S (n + 1) := by
      intro p hp
      have hp' := (bigJFixed_surviving_pairs_finite ω pos hω hpos n).mem_toFinset.mp hp
      refine (bigJFixed_surviving_pairs_finite ω pos hω hpos (n + 1)).mem_toFinset.mpr ?_
      refine ⟨lt_trans hp'.1 (by exact_mod_cast Nat.lt_succ_self (n + 1)),
        le_trans hp'.2.1 (Nat.le_succ n), fun j hmj => le_trans (hp'.2.2 j hmj) (Nat.le_succ n)⟩
    have hsum_lhs : (∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
        (eulerStageMonomial ω degx pos (n + 1) p.1 p.2 *
          laurentToEulerStage ω degx pos (n + 1) (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
            ((e p.1 p.2).coeff (-a)).coeff k) =
        ∑ p ∈ S (n + 1), ∑ᶠ a : ℤ,
          (eulerStageMonomial ω degx pos (n + 1) p.1 p.2 *
            laurentToEulerStage ω degx pos (n + 1) (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
              ((e p.1 p.2).coeff (-a)).coeff k := by
      refine finsum_eq_sum_of_support_subset _ ?_
      intro p hp
      rw [Finset.mem_coe]
      by_contra hnot
      apply hp
      refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
      rw [hmon_zero (n + 1) p hnot, zero_mul, TensorProduct.zero_tmul]
    have hsum_rhs : (∑ᶠ (p : Γ × (J →₀ ℕ)) (a : ℤ),
        (eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
            ((e p.1 p.2).coeff (-a)).coeff k) =
        ∑ p ∈ S (n + 1), ∑ᶠ a : ℤ,
          (eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
              ((e p.1 p.2).coeff (-a)).coeff k := by
      refine finsum_eq_sum_of_support_subset _ ?_
      intro p hp
      rw [Finset.mem_coe]
      apply hS_sub
      by_contra hnot
      apply hp
      refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
      rw [hmon_zero n p hnot, zero_mul, TensorProduct.zero_tmul]
    rw [hsum_lhs, hsum_rhs, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    let Apk : Finset ℤ := (hfin p.1 p.2 k).toFinset
    have hA1 : (∑ᶠ a : ℤ,
        (eulerStageMonomial ω degx pos (n + 1) p.1 p.2 *
          laurentToEulerStage ω degx pos (n + 1) (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
            ((e p.1 p.2).coeff (-a)).coeff k) =
        ∑ a ∈ Apk,
          (eulerStageMonomial ω degx pos (n + 1) p.1 p.2 *
            laurentToEulerStage ω degx pos (n + 1) (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
              ((e p.1 p.2).coeff (-a)).coeff k := by
      refine finsum_eq_sum_of_support_subset _ ?_
      intro a ha
      rw [Finset.mem_coe]
      refine (hfin p.1 p.2 k).mem_toFinset.mpr ?_
      intro hz; apply ha; dsimp only; rw [hz, TensorProduct.tmul_zero]
    have hA2 : (∑ᶠ a : ℤ,
        (eulerStageMonomial ω degx pos n p.1 p.2 *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
            ((e p.1 p.2).coeff (-a)).coeff k) =
        ∑ a ∈ Apk,
          (eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (LaurentPolynomial.T a)) ⊗ₜ[ℂ]
              ((e p.1 p.2).coeff (-a)).coeff k := by
      refine finsum_eq_sum_of_support_subset _ ?_
      intro a ha
      rw [Finset.mem_coe]
      refine (hfin p.1 p.2 k).mem_toFinset.mpr ?_
      intro hz; apply ha; dsimp only; rw [hz, TensorProduct.tmul_zero]
    rw [hA1, hA2, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, map_mul]
    have hm1 : eulerStageTransition ω degx pos n (eulerStageMonomial ω degx pos (n + 1) p.1 p.2) =
        eulerStageMonomial ω degx pos n p.1 p.2 := by
      rw [eulerStageTransition_def, eulerStageMonomial_def, eulerStageMonomial_def]
      exact Ideal.Quotient.factorₐ_apply_mk _ _ _
    have hm2 : eulerStageTransition ω degx pos n
        (laurentToEulerStage ω degx pos (n + 1) (LaurentPolynomial.T a)) =
        laurentToEulerStage ω degx pos n (LaurentPolynomial.T a) := by
      rw [eulerStageTransition_def, laurentToEulerStage_def, laurentToEulerStage_def,
        AlgHom.comp_apply, AlgHom.comp_apply]
      exact Ideal.Quotient.factorₐ_apply_mk _ _ _
    rw [hm1, hm2]
  exact ⟨f, (hasInverseLambdaStageCoefficients_iff ω degx pos e f).mpr ⟨htrans, hcoeff_eq⟩⟩

/-- If every nonzero curve class has energy at least `1` and the origin expansion `e 0 0` is
`T 1` in inverse-lambda degree `0`, then stage `0` of any compatible stage sequence realizing `e`
is `z ⊗ 1`. -/
theorem bigJFixed_stage_zero_eq {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ H)
    (hω_pos : ∀ d : Γ, d ≠ 0 → (1 : ℝ) ≤ ω d)
    (e : Γ → (J →₀ ℕ) → LaurentSeries (LaurentPolynomial H))
    (f : ∀ n, EulerLoopStage ω degx pos H n)
    (hf : HasInverseLambdaStageCoefficients ω degx pos e f)
    (he0 : e 0 0 = HahnSeries.single 0 (LaurentPolynomial.T 1)) :
    f 0 = (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω degx pos 0)) ⊗ₜ[ℂ] (1 : H) := by
  classical
  apply eulerLoopCoeff_ext_of_basis ω degx pos b 0
  intro k
  rw [((hasInverseLambdaStageCoefficients_iff ω degx pos e f).mp hf).2 0 k]
  have hzero_other : ∀ p : Γ × (J →₀ ℕ), p ≠ (0, 0) →
      eulerStageMonomial ω degx pos 0 p.1 p.2 = 0 := by
    intro p hp
    apply eulerStageMonomial_eq_zero_of_not
    intro h
    have hd : p.1 = 0 := by
      by_contra hne
      have h1 := hω_pos p.1 hne
      have h2 : ω p.1 < 1 := by simpa using h.1
      linarith
    have hm : p.2 = 0 := by
      ext j
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have hle : p.2 j ≤ p.2.degree := by
        rw [Finsupp.degree_apply]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hne)
      have h0 : p.2.degree = 0 := Nat.eq_zero_of_le_zero h.2.1
      omega
    exact hp (Prod.ext hd hm)
  have h00 : eulerStageMonomial ω degx pos 0 (0 : Γ) (0 : J →₀ ℕ) = 1 := by
    rw [eulerStageMonomial_def, eulerPolyMonomial_zero, Finsupp.toMultiset_zero,
      Multiset.sort_zero, List.map_nil, List.prod_nil, mul_one, map_one]
  rw [finsum_eq_single _ ((0 : Γ), (0 : J →₀ ℕ)) (fun p hp => by
    refine finsum_eq_zero_of_forall_eq_zero fun a => ?_
    rw [hzero_other p hp, zero_mul, TensorProduct.zero_tmul])]
  dsimp only
  simp only [h00, one_mul, he0]
  rw [finsum_eq_single _ (0 : ℤ) (fun a ha => by
    have hna : (-a : ℤ) ≠ 0 := neg_ne_zero.mpr ha
    rw [HahnSeries.coeff_single_of_ne hna]
    simp)]
  rw [neg_zero, HahnSeries.coeff_single_same, LaurentPolynomial.T_zero, map_one]
  rw [eulerLoopCoeff_def, LinearMap.rTensor_tmul]
  change (1 : EulerStage ω degx pos 0) ⊗ₜ[ℂ] ((LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial H).coeff k) =
    (HahnSeries.single (1 : ℤ) (1 : EulerStage ω degx pos 0)).coeff k ⊗ₜ[ℂ] (1 : H)
  have hT : (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial H).coeff k =
      if (1 : ℤ) = k then 1 else 0 := by
    have h1 := LaurentPolynomial.coeff_C_mul_T (1 : H) 1 k
    rw [map_one, one_mul] at h1
    exact h1
  rw [hT]
  by_cases hk : k = 1
  · subst hk
    rw [HahnSeries.coeff_single_same, ite_eq_left rfl]
  · rw [HahnSeries.coeff_single_of_ne hk, ite_eq_right (Ne.symm hk),
      TensorProduct.tmul_zero, TensorProduct.zero_tmul]

end HodgeAtoms
