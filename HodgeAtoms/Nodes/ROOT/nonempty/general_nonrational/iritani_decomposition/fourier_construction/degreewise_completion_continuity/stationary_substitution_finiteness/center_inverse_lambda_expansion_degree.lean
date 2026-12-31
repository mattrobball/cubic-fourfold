module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.api
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.monomial
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.zero
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.divide
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.exists
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.exists_homogeneous
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.exists_general
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree
public import HodgeAtoms.Nodes.«def».iritani.localized_borel_loop_degree.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopGrading.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.linear_inversion.basic
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.constant_loops_span
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.homogeneity
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.lambda_translate_degree
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

public noncomputable section

open CategoryTheory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

theorem centerInverseLambdaExpansion_coeff_degree_eq (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (x : LocalizedBorelLoopCohomology F ℂ) (C : ℤ)
      (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      x ∈ localizedBorelLoopDegree F ℂ C →
      CenterInverseLambdaExpansion F x e →
      ∀ (j m : ℤ) (k : ℕ),
        (((e.coeff j).coeff m) k ≠ 0) → (k : ℤ) + 2 * m - 2 * j = C := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro x C e hx he
  let H := OrdinaryCohomologyRing F ℂ
  let A := LaurentPolynomial H
  let B := BorelLoopCohomologyRing F ℂ
  let Loc := LocalizedBorelLoopCohomology F ℂ
  let K := HomogeneousParameterLocalization ℂ
  let ev := fixedDivisorBorelLaurentEvaluation F
  let triv : ∀ (t : ℂˣ) (x : F), t • x = x := fun _ _ => rfl
  let E := borelTrivialActionPolynomialEquiv F triv
  have hTensorAlgMap : ∀ r : MvPolynomial Bool ℂ,
      (1 : K) ⊗ₜ[MvPolynomial Bool ℂ] (algebraMap (MvPolynomial Bool ℂ) B r) =
        algebraMap (MvPolynomial Bool ℂ) Loc r := by
    intro r
    rw [IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) K Loc]
    rw [Algebra.TensorProduct.algebraMap_apply]
    have hsmul1 : (algebraMap (MvPolynomial Bool ℂ) B r) = r • (1 : B) := by
      rw [Algebra.smul_def, mul_one]
    have hsmul2 : (algebraMap (MvPolynomial Bool ℂ) K r) = r • (1 : K) := by
      rw [Algebra.smul_def, mul_one]
    rw [hsmul1, hsmul2]
    change (1 : K) ⊗ₜ[MvPolynomial Bool ℂ] (r • (1 : B)) =
      (r • (1 : K)) ⊗ₜ[MvPolynomial Bool ℂ] (1 : B)
    rw [TensorProduct.smul_tmul]
  have hXtrue : algebraMap (MvPolynomial Bool ℂ) B (MvPolynomial.X true) =
      Polynomial.C (borelLambda F ℂ) := by
    let e : Subring.center (BorelCohomologyRing F ℂ) :=
      ⟨borelLambda F ℂ, Subring.mem_center_iff.mpr (fun x => (borelLambda_comm F ℂ x).symm)⟩
    change (borelLoopParamCenterHom F e (MvPolynomial.X true)).1 = Polynomial.C (borelLambda F ℂ)
    rw [borelLoopParamCenterHom_X_true]
  have hincZ : Algebra.TensorProduct.includeRight (Polynomial.X : B) = localizedZ F := by
    rw [Algebra.TensorProduct.includeRight_apply, ← borelLoopAlgebra_algebraMap_X_false]
    rw [hTensorAlgMap]
    rw [localizedZ_def]
  have hincLam : Algebra.TensorProduct.includeRight (Polynomial.C (borelLambda F ℂ)) = localizedLambda F := by
    rw [Algebra.TensorProduct.includeRight_apply, ← hXtrue]
    rw [hTensorAlgMap]
    rw [localizedLambda_def]
  have hincOrd : ∀ h : H,
      Algebra.TensorProduct.includeRight
        (Polynomial.C (ordinaryToBorelCohomology F triv h)) = embedOrdinaryToLocalized F h := by
    intro h
    rw [Algebra.TensorProduct.includeRight_apply]
    rw [← (trivialActionLocalizedHom_spec F triv).1 1 h]
    rw [← embedOrdinaryToLocalized_spec.1 F h]
  have hE_pure : ∀ (k ℓ : ℕ) (a : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) ℓ),
      ∀ r : ℕ, r ≠ ℓ + 2 * k →
        (E (Polynomial.monomial k
          (DirectSum.of (fun q : ℕ => ((TopCat.of F).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) ℓ a))) r = 0 := by
    intro k ℓ a r hr
    have h1 : E (Polynomial.monomial k
        (DirectSum.of (fun q : ℕ => ((TopCat.of F).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) ℓ a)) =
        ordinaryToBorelCohomology F triv
          (DirectSum.of (fun q : ℕ => ((TopCat.of F).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) ℓ a) *
          borelLambda F ℂ ^ k := by
      rw [show Polynomial.monomial k (DirectSum.of (fun q : ℕ => ((TopCat.of F).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) ℓ a) =
          Polynomial.C (DirectSum.of (fun q : ℕ => ((TopCat.of F).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) ℓ a) * Polynomial.X ^ k by
        rw [Polynomial.C_mul_X_pow_eq_monomial]]
      rw [map_mul, map_pow, (borelTrivialActionPolynomialEquiv_spec F triv).1,
        (borelTrivialActionPolynomialEquiv_spec F triv).2]
    rw [h1, (borelLambda_pow_mul_ordinary F triv ℓ k (ℓ + 2 * k) (by omega) a)]
    exact DirectSum.of_eq_of_ne (ℓ + 2 * k) r _ hr
  have hE_homog_reflect :
      ∀ (q : Polynomial H) (d : ℤ),
        (∀ r : ℕ, (r : ℤ) ≠ d → (E q) r = 0) →
        ∀ (k ℓ : ℕ), ((q.coeff k) ℓ ≠ 0) → (ℓ : ℤ) + 2 * (k : ℤ) = d := by
    intro q d hq k ℓ hkℓ
    classical
    by_contra hne
    let m0 : ℕ := ℓ + 2 * k
    let t : (Σ i : ℕ, ℕ) → Polynomial H := fun p =>
      Polynomial.monomial p.1 (DirectSum.of (fun q : ℕ => ((TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q : Type)) p.2 ((q.coeff p.1) p.2))
    let S : Finset (Σ i : ℕ, ℕ) := q.support.sigma fun i => DFinsupp.support (q.coeff i)
    have hq_sum : q = ∑ p ∈ S, t p := by
      conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow q]
      calc ∑ i ∈ q.support, Polynomial.C (q.coeff i) * Polynomial.X ^ i
          = ∑ i ∈ q.support, Polynomial.monomial i (q.coeff i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [Polynomial.C_mul_X_pow_eq_monomial]
        _ = ∑ i ∈ q.support, Polynomial.monomial i
              (∑ ℓ ∈ DFinsupp.support (q.coeff i), DirectSum.of _ ℓ ((q.coeff i) ℓ)) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [DirectSum.sum_support_of (q.coeff i)]
        _ = ∑ i ∈ q.support, ∑ ℓ ∈ DFinsupp.support (q.coeff i), t ⟨i, ℓ⟩ := by
            apply Finset.sum_congr rfl
            intro i _
            simp only [t, map_sum]
        _ = ∑ p ∈ S, t p := by
            rw [Finset.sum_sigma']
    let Sm : Finset (Σ i : ℕ, ℕ) := S.filter (fun p => p.2 + 2 * p.1 = m0)
    let qm : Polynomial H := ∑ p ∈ Sm, t p
    have hE_t_pure : ∀ p : Σ i : ℕ, ℕ, ∀ r : ℕ, r ≠ p.2 + 2 * p.1 →
        (E (t p)) r = 0 := by
      intro p r hr
      exact hE_pure p.1 p.2 ((q.coeff p.1) p.2) r hr
    have hEqm_pure : ∀ r : ℕ, r ≠ m0 → (E qm) r = 0 := by
      intro r hr
      change (E (∑ p ∈ Sm, t p)) r = 0
      rw [map_sum, DFinsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun p hp => by
        have hpdeg : p.2 + 2 * p.1 = m0 := (Finset.mem_filter.mp hp).2
        exact hE_t_pure p r (by omega)
    have hqm_comp : (E qm) m0 = ∑ p ∈ Sm, (E (t p)) m0 := by
      change (E (∑ p ∈ Sm, t p)) m0 = _
      rw [map_sum, DFinsupp.finsetSum_apply]
    have hq_comp : (E q) m0 = ∑ p ∈ S, (E (t p)) m0 := by
      rw [hq_sum, map_sum, DFinsupp.finsetSum_apply]
    have hfilter_eq : (∑ p ∈ S, (E (t p)) m0) = ∑ p ∈ Sm, (E (t p)) m0 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases hpm : p.2 + 2 * p.1 = m0
      · simp [hpm]
      · have hzero : (E (t p)) m0 = 0 := hE_t_pure p m0 (by omega)
        simp [hpm, hzero]
    have hEq_zero : E qm = 0 := by
      apply DFinsupp.ext
      intro r
      by_cases hr : r = m0
      · subst hr
        have hq0 : (E q) m0 = 0 := hq m0 (by simpa [m0] using hne)
        rw [hqm_comp, ← hfilter_eq, ← hq_comp, hq0]
        rfl
      · exact hEqm_pure r hr
    have hqm0 : qm = 0 := E.injective (by rw [hEq_zero, map_zero])
    have hk_supp : k ∈ q.support := by
      rw [Polynomial.mem_support_iff]
      intro h0
      apply hkℓ
      rw [h0]
      rfl
    have hℓ_supp : ℓ ∈ DFinsupp.support (q.coeff k) := by
      rw [DFinsupp.mem_support_iff]
      exact hkℓ
    have hp0Sm : (⟨k, ℓ⟩ : Σ i : ℕ, ℕ) ∈ Sm := by
      rw [Finset.mem_filter, Finset.mem_sigma]
      exact ⟨⟨hk_supp, hℓ_supp⟩, rfl⟩
    have hcoeff_qm : ((qm.coeff k) ℓ) = ((q.coeff k) ℓ) := by
      have hsumcoeff : qm.coeff k = ∑ p ∈ Sm, (t p).coeff k := by
        change (∑ p ∈ Sm, t p).coeff k = _
        rw [Polynomial.finsetSum_coeff]
      rw [hsumcoeff, DFinsupp.finsetSum_apply]
      have hsingle : (∑ p ∈ Sm, ((t p).coeff k) ℓ) = ((t ⟨k, ℓ⟩).coeff k) ℓ := by
        refine Finset.sum_eq_single (⟨k, ℓ⟩ : Σ i : ℕ, ℕ) ?_ ?_
        · intro p hp hpne
          have hpdeg : p.2 + 2 * p.1 = m0 := (Finset.mem_filter.mp hp).2
          have hpk : p.1 ≠ k := by
            intro hpk
            apply hpne
            have hp2 : p.2 = ℓ := by
              dsimp [m0] at hpdeg
              omega
            cases p with
            | mk i j => simp_all
          simp only [t, Polynomial.coeff_monomial, Finsupp.single_apply, if_neg hpk,
            DFinsupp.zero_apply]
        · intro hnot
          exact absurd hp0Sm hnot
      rw [hsingle]
      simp [t, Polynomial.coeff_monomial]
    have hzero_at : ((qm.coeff k) ℓ) = 0 := by
      rw [hqm0]
      simp
    exact hkℓ (by rw [← hcoeff_qm, hzero_at])
  have hconst_exp : ∀ a : A,
      CenterInverseLambdaExpansion F (ev a) (HahnSeries.single 0 a) := by
    intro a
    have hone : CenterInverseLambdaExpansion F (1 : Loc) (HahnSeries.single 0 (1 : A)) := by
      have h := centerInverseLambdaExpansion_monomial F (1 : H) 0
      simpa using h
    have hshift : ∀ n : ℤ, (HahnSeries.single (0 : ℤ) a).coeff n =
        a * (HahnSeries.single (0 : ℤ) (1 : A)).coeff n := by
      intro n
      by_cases hn : n = 0
      · subst hn
        simp
      · have hn0 : n ≠ 0 := hn
        simp [hn0]
    have h := centerInverseLambdaExpansion_laurent_mul F a 1
      (HahnSeries.single 0 (1 : A)) (HahnSeries.single 0 a) hshift hone
    simpa using h
  have hlam_pow : ∀ (a : A) (k : ℕ),
      CenterInverseLambdaExpansion F (ev a * localizedLambda F ^ k)
        (HahnSeries.single (-(k : ℤ)) a) := by
    intro a k
    induction k with
    | zero =>
      simpa using hconst_exp a
    | succ k ih =>
      let e' : LaurentSeries A := HahnSeries.single (-((k + 1 : ℕ) : ℤ)) a
      have he' : ∀ n : ℤ, e'.coeff n = (HahnSeries.single (-(k : ℤ)) a).coeff (n + 1) := by
        intro n
        simp only [e', HahnSeries.coeff_single]
        by_cases h : n + 1 = -(k : ℤ)
        · have hn : n = -((k + 1 : ℕ) : ℤ) := by push_cast at h; omega
          rw [if_pos h, if_pos hn]
        · have hn : n ≠ -((k + 1 : ℕ) : ℤ) := by
            intro h2; apply h; push_cast at h2; omega
          rw [if_neg h, if_neg hn]
      have h := centerInverseLambdaExpansion_lambda_mul F
        (ev a * localizedLambda F ^ k) (HahnSeries.single (-(k : ℤ)) a) e' he' ih
      have hcomm : Commute (ev a) (localizedLambda F) := by
        rw [localizedLambda_def]
        exact (Algebra.commutes (MvPolynomial.X true) (ev a)).symm
      have hclass : localizedLambda F * (ev a * localizedLambda F ^ k) =
          ev a * localizedLambda F ^ (k + 1) := by
        rw [← mul_assoc, ← hcomm.eq, mul_assoc, ← pow_succ']
      rw [← hclass]
      exact h
  have hden_coeff_formula :
      ∀ (sval : MvPolynomial Bool ℂ) (m : ℕ), sval.IsHomogeneous m →
        ∃ c : ℕ → ℂ,
          ∀ k : ℕ,
            (let zc : Subalgebra.center ℂ A :=
              ⟨LaurentPolynomial.T 1, Subalgebra.mem_center_iff.mpr
                (fun b1 => (LaurentPolynomial.commute_T 1 b1).symm.eq)⟩;
             let sp : Polynomial (Subalgebra.center ℂ A) :=
              MvPolynomial.aeval (fun b => bif b then Polynomial.X else Polynomial.C zc) sval;
             let den : Polynomial A := sp.map (Subalgebra.center ℂ A).val.toRingHom;
             den.coeff k = algebraMap ℂ A (c k) *
              LaurentPolynomial.T ((m : ℤ) - (k : ℤ))) := by
    intro sval m hsval
    let zc : Subalgebra.center ℂ A :=
      ⟨LaurentPolynomial.T 1, Subalgebra.mem_center_iff.mpr
        (fun b1 => (LaurentPolynomial.commute_T 1 b1).symm.eq)⟩
    let θ : MvPolynomial Bool ℂ →ₐ[ℂ] Polynomial (Subalgebra.center ℂ A) :=
      MvPolynomial.aeval (fun b => bif b then Polynomial.X else Polynomial.C zc)
    let sp : Polynomial (Subalgebra.center ℂ A) := θ sval
    let den : Polynomial A := sp.map (Subalgebra.center ℂ A).val.toRingHom
    have hθ_coeff : ∀ (e : Bool →₀ ℕ) (c : ℂ) (r : ℕ),
        (Polynomial.map (Subalgebra.center ℂ A).val.toRingHom
          (θ (MvPolynomial.monomial e c))).coeff r =
          if r = e true then algebraMap ℂ A c * LaurentPolynomial.T (e false : ℤ) else 0 := by
      intro e c r
      rw [MvPolynomial.aeval_monomial]
      change (Polynomial.map (Subalgebra.center ℂ A).val.toRingHom
        ((algebraMap ℂ (Polynomial (Subalgebra.center ℂ A)) c) *
          (e.prod fun i k => (bif i then Polynomial.X else Polynomial.C zc) ^ k))).coeff r = _
      rw [Finsupp.prod_fintype _ _ (fun i => by simp), Fintype.prod_bool]
      change (Polynomial.map (Subalgebra.center ℂ A).val.toRingHom
        ((algebraMap ℂ (Polynomial (Subalgebra.center ℂ A)) c) *
          ((Polynomial.X : Polynomial (Subalgebra.center ℂ A)) ^ e true *
           (Polynomial.C zc : Polynomial (Subalgebra.center ℂ A)) ^ e false))).coeff r = _
      have hmapC : Polynomial.map (Subalgebra.center ℂ A).val.toRingHom
          (algebraMap ℂ (Polynomial (Subalgebra.center ℂ A)) c) =
          (Polynomial.C (algebraMap ℂ A c) : Polynomial A) := by
        simp
      have hmapzc : Polynomial.map (Subalgebra.center ℂ A).val.toRingHom
          (Polynomial.C zc : Polynomial (Subalgebra.center ℂ A)) =
          (Polynomial.C (LaurentPolynomial.T 1) : Polynomial A) := by
        simp [zc]
      rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_pow,
        Polynomial.map_X, hmapC, hmapzc]
      have hcomm : (Polynomial.X : Polynomial A) ^ e true *
          (Polynomial.C (LaurentPolynomial.T 1) : Polynomial A) ^ e false =
          (Polynomial.C (LaurentPolynomial.T 1) : Polynomial A) ^ e false *
            Polynomial.X ^ e true :=
        (Polynomial.commute_X_pow ((Polynomial.C (LaurentPolynomial.T 1) : Polynomial A) ^ e false) (e true)).eq
      have hpow : (Polynomial.C (LaurentPolynomial.T 1) : Polynomial A) ^ e false =
          Polynomial.C (LaurentPolynomial.T (e false : ℤ)) := by
        rw [← map_pow, LaurentPolynomial.T_pow]
        simp
      rw [hcomm, ← mul_assoc, hpow, ← Polynomial.C_mul]
      rw [Polynomial.coeff_C_mul_X_pow]
    have hsum_deg : ∀ e ∈ sval.support, e true + e false = m := by
      intro e he
      have hdeg : e.degree = m := by
        rw [Finsupp.degree_eq_weight_one]
        exact hsval (MvPolynomial.mem_support_iff.mp he)
      have hsum : e.degree = e true + e false := by
        show e.sum (fun _ x => x) = e true + e false
        rw [Finsupp.sum_fintype _ _ (fun i => by simp), Fintype.sum_bool]
      rw [hsum] at hdeg
      exact hdeg
    have hcoeff_eq : ∀ k : ℕ,
        ∃ c : ℂ, den.coeff k = algebraMap ℂ A c *
          LaurentPolynomial.T ((m : ℤ) - (k : ℤ)) := by
      intro k
      have hsp_sum : sp = ∑ e ∈ sval.support, θ (MvPolynomial.monomial e (sval.coeff e)) := by
        change θ sval = _
        rw [← map_sum, ← MvPolynomial.as_sum]
      have hden_sum : den = ∑ e ∈ sval.support,
          Polynomial.map (Subalgebra.center ℂ A).val.toRingHom
            (θ (MvPolynomial.monomial e (sval.coeff e))) := by
        change sp.map (Subalgebra.center ℂ A).val.toRingHom = _
        rw [hsp_sum, Polynomial.map_sum]
      rw [hden_sum, Polynomial.finsetSum_coeff]
      have hterm : ∀ e ∈ sval.support,
          (Polynomial.map (Subalgebra.center ℂ A).val.toRingHom
            (θ (MvPolynomial.monomial e (sval.coeff e)))).coeff k =
            if e true = k then
              algebraMap ℂ A (sval.coeff e) * LaurentPolynomial.T (e false : ℤ)
            else 0 := by
        intro e he
        rw [hθ_coeff]
        by_cases hk : e true = k
        · rw [if_pos hk, if_pos hk.symm]
        · rw [if_neg hk, if_neg (fun h => hk h.symm)]
      rw [Finset.sum_congr rfl hterm]
      by_cases hk : k ≤ m
      · let e0 : Bool →₀ ℕ :=
          Finsupp.single false (m - k) + Finsupp.single true k
        have he0_false : e0 false = m - k := by
          simp [e0]
        have he0_true : e0 true = k := by
          simp [e0]
        have heeq_of_mem : ∀ e ∈ sval.support, e true = k → e = e0 := by
          intro e he htrue
          apply Finsupp.ext
          intro b
          cases b with
          | false =>
            have hdeg := hsum_deg e he
            have hfalse : e false = m - k := by omega
            simp [e0, hfalse]
          | true =>
            simp [e0, htrue]
        refine ⟨sval.coeff e0, ?_⟩
        have hsum_eq : (∑ e ∈ sval.support, if e true = k then
            algebraMap ℂ A (sval.coeff e) * LaurentPolynomial.T (e false : ℤ) else 0) =
            ∑ e ∈ sval.support.filter (fun e => e true = k),
              algebraMap ℂ A (sval.coeff e) * LaurentPolynomial.T (e false : ℤ) := by
          simp only [Finset.sum_filter]
        rw [hsum_eq]
        have hfilter_singleton : sval.support.filter (fun e => e true = k) =
            if e0 ∈ sval.support then {e0} else ∅ := by
          ext e
          by_cases h0 : e0 ∈ sval.support
          · rw [if_pos h0]
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · intro he
              exact heeq_of_mem e he.1 he.2
            · intro he
              rw [he]
              exact ⟨h0, he0_true⟩
          · rw [if_neg h0]
            simp only [Finset.notMem_empty, iff_false, Finset.mem_filter]
            intro he
            apply h0
            rw [← heeq_of_mem e he.1 he.2]
            exact he.1
        rw [hfilter_singleton]
        by_cases h0 : e0 ∈ sval.support
        · rw [if_pos h0, Finset.sum_singleton]
          have hcast : ((m - k : ℕ) : ℤ) = (m : ℤ) - (k : ℤ) := Nat.cast_sub hk
          rw [he0_false, hcast]
        · rw [if_neg h0, Finset.sum_empty]
          have hcoeff0 : sval.coeff e0 = 0 := by
            by_contra hc0
            exact h0 (MvPolynomial.mem_support_iff.mpr hc0)
          rw [hcoeff0]
          simp
      · refine ⟨0, ?_⟩
        have hsum0 : (∑ e ∈ sval.support, if e true = k then
            algebraMap ℂ A (sval.coeff e) * LaurentPolynomial.T (e false : ℤ) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro e he
          rw [if_neg]
          intro hke
          have hdeg := hsum_deg e he
          omega
        rw [hsum0, map_zero, zero_mul]
    choose c hc using hcoeff_eq
    exact ⟨c, hc⟩
  -- main proof
  let HomogA : ℤ → A → Prop := fun d a =>
    ∀ (q : ℤ) (k : ℕ), ((a.coeff q) k ≠ 0) → (k : ℤ) + 2 * q = d
  have homog_zero : ∀ d : ℤ, HomogA d 0 := by
    intro d q k hk
    simp at hk
  have hcoeff_add_A : ∀ (a b : A) (q : ℤ),
      (a + b).coeff q = a.coeff q + b.coeff q := by
    intro a b q
    rw [AddMonoidAlgebra.coeff_add]
    rfl
  have homog_add : ∀ {d : ℤ} {a b : A},
      HomogA d a → HomogA d b → HomogA d (a + b) := by
    intro d a b ha hb q k hk
    rw [hcoeff_add_A] at hk
    change ((a.coeff q) k + (b.coeff q) k) ≠ 0 at hk
    by_cases ha0 : ((a.coeff q) k) = 0
    · have hbk : ((b.coeff q) k) ≠ 0 := by
        intro h0; apply hk; rw [ha0, h0, add_zero]
      exact hb q k hbk
    · exact ha q k ha0
  have hcoeff_sub_A : ∀ (a b : A) (q : ℤ),
      (a - b).coeff q = a.coeff q - b.coeff q := by
    intro a b q
    exact AddMonoidAlgebra.coeff_sub_apply a b q
  have homog_sub : ∀ {d : ℤ} {a b : A},
      HomogA d a → HomogA d b → HomogA d (a - b) := by
    intro d a b ha hb q k hk
    rw [hcoeff_sub_A, DFinsupp.sub_apply] at hk
    by_cases ha0 : ((a.coeff q) k) = 0
    · have hbk : ((b.coeff q) k) ≠ 0 := by
        intro hb0; apply hk; rw [ha0, hb0, sub_zero]
      exact hb q k hbk
    · exact ha q k ha0
  have hscalar_zero : ∀ (cc : ℂ) (k : ℕ),
      ((algebraMap ℂ H cc) k ≠ 0) → k = 0 := by
    intro cc k hk
    by_contra hk0
    apply hk
    rw [Algebra.algebraMap_eq_smul_one]
    change (cc • (1 : H)) k = 0
    rw [one_ordinaryCohomologyRing F]
    change (cc • (DirectSum.of (fun n : ℕ => ((TopCat.of F).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)) 0 _)) k = 0
    rw [DFinsupp.smul_apply, DirectSum.of_eq_of_ne 0 k _ hk0, smul_zero]
  have homog_scalar_T : ∀ (cc : ℂ) (q : ℤ),
      HomogA (2 * q) (algebraMap ℂ A cc * LaurentPolynomial.T q) := by
    intro cc q r k hk
    have hcoeff : (((algebraMap ℂ A cc * LaurentPolynomial.T q :
        LaurentPolynomial H)).coeff r) =
        if q = r then algebraMap ℂ H cc else 0 := by
      rw [show algebraMap ℂ A cc = LaurentPolynomial.C (algebraMap ℂ H cc) from rfl,
        LaurentPolynomial.coeff_C_mul_T]
    rw [hcoeff] at hk
    by_cases hqr : q = r
    · rw [if_pos hqr] at hk
      have hk0 : k = 0 := hscalar_zero cc k hk
      rw [hk0]
      rw [← hqr]
      ring
    · rw [if_neg hqr] at hk
      exact absurd rfl hk
  have hmul_coeff : ∀ (cc : ℂ) (q r : ℤ) (x : A),
      (((algebraMap ℂ A cc * LaurentPolynomial.T q) * x :
        LaurentPolynomial H)).coeff r =
        algebraMap ℂ H cc * x.coeff (r - q) := by
    intro cc q r x
    rw [show algebraMap ℂ A cc = LaurentPolynomial.C (algebraMap ℂ H cc) from rfl]
    rw [mul_assoc, LaurentPolynomial.T_mul, LaurentPolynomial.coeff_C_mul,
      LaurentPolynomial.coeff_mul_T]
  have hmul_mono : ∀ (cc : ℂ) (q d : ℤ) (x : A), HomogA d x →
      HomogA (d + 2 * q) ((algebraMap ℂ A cc * LaurentPolynomial.T q) * x) := by
    intro cc q d x hx r k hk
    rw [hmul_coeff] at hk
    have hcomp : ((algebraMap ℂ H cc * x.coeff (r - q)) k) =
        cc • ((x.coeff (r - q)) k) := by
      rw [← Algebra.smul_def]
      exact DFinsupp.smul_apply cc (x.coeff (r - q)) k
    rw [hcomp] at hk
    have hxk : ((x.coeff (r - q)) k) ≠ 0 := by
      intro h0; apply hk; rw [h0, smul_zero]
    have h1 := hx (r - q) k hxk
    omega
  have hsum_hom : ∀ {ι : Type} [DecidableEq ι] (t : Finset ι)
      (se : ι → LaurentSeries A) (d : ℤ → ℤ),
      (∀ i ∈ t, ∀ j, HomogA (d j) (se i |>.coeff j)) →
      ∀ j, HomogA (d j) ((∑ i ∈ t, se i).coeff j) := by
    intro ι _ t se d h
    induction t using Finset.induction_on with
    | empty =>
      intro j
      have hz : (∑ i ∈ (∅ : Finset ι), se i) = 0 := Finset.sum_empty
      rw [hz]
      exact homog_zero (d j)
    | insert a t ha ih =>
      intro j
      rw [Finset.sum_insert ha, HahnSeries.coeff_add]
      exact homog_add (h a (Finset.mem_insert_self a t) j)
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) j)
  have hmain : ∀ y ∈ localizedBorelLoopDegree F ℂ C,
      ∀ e, CenterInverseLambdaExpansion F y e →
        ∀ (j m : ℤ) (k : ℕ),
          (((e.coeff j).coeff m) k ≠ 0) → (k : ℤ) + 2 * m - 2 * j = C := by
    intro y hy
    rw [localizedBorelLoopDegree_eq_span] at hy
    induction hy using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ⟨P, ng, s, mg, hP, hs, hdeg, ha_eq⟩
      subst ha_eq
      intro e he j mj k hk
      -- generator fraction
      let zc : Subalgebra.center ℂ A :=
        ⟨LaurentPolynomial.T 1, Subalgebra.mem_center_iff.mpr
          (fun b1 => (LaurentPolynomial.commute_T 1 b1).symm.eq)⟩
      let θ : MvPolynomial Bool ℂ →ₐ[ℂ] Polynomial (Subalgebra.center ℂ A) :=
        MvPolynomial.aeval (fun b => bif b then Polynomial.X else Polynomial.C zc)
      let sp : Polynomial (Subalgebra.center ℂ A) := θ (s : MvPolynomial Bool ℂ)
      let den : Polynomial A := sp.map (Subalgebra.center ℂ A).val.toRingHom
      have hsval_ne : (s : MvPolynomial Bool ℂ) ≠ 0 := by
        have hmem : ∀ t ∈ Submonoid.closure
            {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}, t ≠ 0 := by
          intro t ht
          induction ht using Submonoid.closure_induction with
          | mem x hx => exact hx.1
          | one => exact one_ne_zero
          | mul x y _ _ hx hy => exact mul_ne_zero hx hy
        exact hmem s.val s.property
      have hsplead : IsUnit sp.leadingCoeff := by
        simpa [sp, θ, zc] using
          (isUnit_leadingCoeff_aeval_of_isHomogeneous_ne_zero (F := F)
            (d := (s : MvPolynomial Bool ℂ)) (n := mg) hsval_ne hs)
      have hdenval : den.eval₂ ev (localizedLambda F) =
          algebraMap (MvPolynomial Bool ℂ) Loc (s : MvPolynomial Bool ℂ) := by
        simpa [den, sp, θ, zc, ev, Loc] using
          (polynomial_map_aeval_eval₂_eq_algebraMap F (s : MvPolynomial Bool ℂ))
      have hdenunit : IsUnit (den.eval₂ ev (localizedLambda F)) := by
        rw [hdenval, IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) K Loc]
        exact (IsLocalization.map_units K s).map (algebraMap K Loc)
      obtain ⟨cden, hcden⟩ := hden_coeff_formula (s : MvPolynomial Bool ℂ) mg hs
      have hcden' : ∀ k : ℕ, den.coeff k = algebraMap ℂ A (cden k) *
          LaurentPolynomial.T ((mg : ℤ) - (k : ℤ)) := by
        intro k
        simpa [den, sp, θ, zc] using hcden k
      have hmk_self : (algebraMap (MvPolynomial Bool ℂ) K (s : MvPolynomial Bool ℂ)) *
          Localization.mk 1 s = 1 := by
        rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul]
        exact Localization.mk_self s
      have hden_eq_y : den.eval₂ ev (localizedLambda F) *
          (Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] P) =
          (1 : K) ⊗ₜ[MvPolynomial Bool ℂ] P := by
        rw [hdenval, IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) K Loc]
        have hmap := Algebra.TensorProduct.algebraMap_apply (R := MvPolynomial Bool ℂ)
          (S := K) (A := K) (B := B)
          (algebraMap (MvPolynomial Bool ℂ) K (s : MvPolynomial Bool ℂ))
        rw [hmap]
        simp only [Algebra.algebraMap_self_apply]
        rw [Algebra.TensorProduct.tmul_mul_tmul, hmk_self]
        simp
      -- numerator expansion
      have hdecomp_b : ∀ b : BorelCohomologyRing F ℂ,
          Algebra.TensorProduct.includeRight (Polynomial.C b) =
            ∑ l ∈ (E.symm b).support,
              embedOrdinaryToLocalized F ((E.symm b).coeff l) * localizedLambda F ^ l := by
        intro b
        let q := E.symm b
        have hE_q : E q = b := E.apply_symm_apply b
        have hb_sum : b = ∑ l ∈ q.support,
            ordinaryToBorelCohomology F triv (q.coeff l) * borelLambda F ℂ ^ l := by
          calc b = E q := hE_q.symm
            _ = E (∑ l ∈ q.support, Polynomial.C (q.coeff l) * Polynomial.X ^ l) :=
                congrArg E (Polynomial.as_sum_support_C_mul_X_pow q)
            _ = ∑ l ∈ q.support, E (Polynomial.C (q.coeff l) * Polynomial.X ^ l) :=
                map_sum _ _ _
            _ = ∑ l ∈ q.support,
                ordinaryToBorelCohomology F triv (q.coeff l) * borelLambda F ℂ ^ l := by
                apply Finset.sum_congr rfl
                intro l _
                rw [map_mul, map_pow, (borelTrivialActionPolynomialEquiv_spec F triv).1,
                  (borelTrivialActionPolynomialEquiv_spec F triv).2]
        calc Algebra.TensorProduct.includeRight (Polynomial.C b)
            = Algebra.TensorProduct.includeRight
                (Polynomial.C (∑ l ∈ q.support,
                  ordinaryToBorelCohomology F triv (q.coeff l) * borelLambda F ℂ ^ l)) := by
                rw [hb_sum]
            _ = Algebra.TensorProduct.includeRight
                (∑ l ∈ q.support, Polynomial.C
                  (ordinaryToBorelCohomology F triv (q.coeff l) * borelLambda F ℂ ^ l)) := by
                rw [map_sum]
            _ = ∑ l ∈ q.support, Algebra.TensorProduct.includeRight
                (Polynomial.C (ordinaryToBorelCohomology F triv (q.coeff l) * borelLambda F ℂ ^ l)) :=
                map_sum _ _ _
            _ = ∑ l ∈ q.support,
                embedOrdinaryToLocalized F (q.coeff l) * localizedLambda F ^ l := by
                apply Finset.sum_congr rfl
                intro l _
                rw [show Polynomial.C (ordinaryToBorelCohomology F triv (q.coeff l) *
                    borelLambda F ℂ ^ l) =
                    Polynomial.C (ordinaryToBorelCohomology F triv (q.coeff l)) *
                      Polynomial.C (borelLambda F ℂ) ^ l by rw [map_mul, map_pow]]
                rw [map_mul, map_pow, hincOrd (q.coeff l), hincLam]
      have hZ_comm : ∀ q : Loc, localizedZ F * q = q * localizedZ F := by
        intro q
        rw [localizedZ_def]
        exact Algebra.commutes (MvPolynomial.X false) q
      have hZpow_comm : ∀ (i : ℕ) (q : Loc),
          localizedZ F ^ i * q = q * localizedZ F ^ i := by
        intro i q
        induction i with
        | zero => simp
        | succ i ih =>
          rw [pow_succ, mul_assoc, hZ_comm, ← mul_assoc, ih, mul_assoc]
      let qfun : ℕ → Polynomial H := fun i => E.symm (P.coeff i)
      let termSeries (i l : ℕ) : LaurentSeries A :=
        HahnSeries.single (-(l : ℤ))
          (LaurentPolynomial.T (i : ℤ) * LaurentPolynomial.C ((qfun i).coeff l))
      let termClass (i l : ℕ) : Loc :=
        localizedZ F ^ i * embedOrdinaryToLocalized F ((qfun i).coeff l) *
          localizedLambda F ^ l
      let e_y : LaurentSeries A :=
        ∑ i ∈ P.support, ∑ l ∈ (qfun i).support, termSeries i l
      have hPdecomp : (1 : K) ⊗ₜ[MvPolynomial Bool ℂ] P =
          ∑ i ∈ P.support, ∑ l ∈ (qfun i).support, termClass i l := by
        calc (1 : K) ⊗ₜ[MvPolynomial Bool ℂ] P
            = Algebra.TensorProduct.includeRight P :=
                (Algebra.TensorProduct.includeRight_apply P).symm
          _ = Algebra.TensorProduct.includeRight (∑ i ∈ P.support,
                Polynomial.C (P.coeff i) * Polynomial.X ^ i) :=
                congrArg Algebra.TensorProduct.includeRight
                  (Polynomial.as_sum_support_C_mul_X_pow P)
          _ = ∑ i ∈ P.support, Algebra.TensorProduct.includeRight
                (Polynomial.C (P.coeff i) * Polynomial.X ^ i) := map_sum _ _ _
          _ = ∑ i ∈ P.support, ∑ l ∈ (qfun i).support, termClass i l := by
                apply Finset.sum_congr rfl
                intro i _
                rw [map_mul, map_pow, hincZ, hdecomp_b (P.coeff i)]
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro l _
                rw [← hZpow_comm i (embedOrdinaryToLocalized F ((qfun i).coeff l) *
                  localizedLambda F ^ l), ← mul_assoc]
      -- expansion of each numerator term
      have hterm_exp : ∀ i l : ℕ,
          CenterInverseLambdaExpansion F (termClass i l) (termSeries i l) := by
        intro i l
        have hzi : localizedZ F ^ i = ev (LaurentPolynomial.T (i : ℤ)) := by
          rw [localizedZ_def]
          exact (fixedDivisorBorelLaurentEvaluation_spec F).2.2 i |>.symm
        have hemb : embedOrdinaryToLocalized F ((qfun i).coeff l) =
            ev (LaurentPolynomial.C ((qfun i).coeff l)) :=
          ((fixedDivisorBorelLaurentEvaluation_spec F).1 _).symm
        have hclass_eq : termClass i l =
            ev (LaurentPolynomial.T (i : ℤ) *
              LaurentPolynomial.C ((qfun i).coeff l)) * localizedLambda F ^ l := by
          dsimp [termClass]
          rw [hzi, hemb, ← map_mul]
        rw [hclass_eq]
        exact hlam_pow _ l
      have hsum_exp : ∀ {ι : Type} [DecidableEq ι] (t : Finset ι)
          (cl : ι → Loc) (se : ι → LaurentSeries A),
          (∀ i ∈ t, CenterInverseLambdaExpansion F (cl i) (se i)) →
          CenterInverseLambdaExpansion F (∑ i ∈ t, cl i) (∑ i ∈ t, se i) := by
        classical
        intro ι _ t cl se h
        induction t using Finset.induction_on with
        | empty =>
          simpa using centerInverseLambdaExpansion_zero F
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have h1 := h a (Finset.mem_insert_self a t)
          have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
          have hcomb := centerInverseLambdaExpansion_add_smul F (cl a) (∑ i ∈ t, cl i)
            (se a) (∑ i ∈ t, se i) 1 h1 h2
          simpa using hcomb
      have hinner_exp : ∀ i, CenterInverseLambdaExpansion F
          (∑ l ∈ (qfun i).support, termClass i l)
          (∑ l ∈ (qfun i).support, termSeries i l) := by
        intro i
        exact hsum_exp (qfun i).support (fun l => termClass i l) (fun l => termSeries i l)
          (fun l _ => hterm_exp i l)
      have houter_exp := hsum_exp P.support
        (fun i => ∑ l ∈ (qfun i).support, termClass i l)
        (fun i => ∑ l ∈ (qfun i).support, termSeries i l)
        (fun i _ => hinner_exp i)
      have he_y : CenterInverseLambdaExpansion F ((1 : K) ⊗ₜ[MvPolynomial Bool ℂ] P) e_y := by
        rw [show (1 : K) ⊗ₜ[MvPolynomial Bool ℂ] P =
            ∑ i ∈ P.support, ∑ l ∈ (qfun i).support, termClass i l from hPdecomp]
        simpa [e_y] using houter_exp
      have hterm_hom : ∀ (i l : ℕ) (h : H)
          (hh : ∀ k : ℕ, h k ≠ 0 → (k : ℤ) + 2*(i:ℤ) + 2*(l:ℤ) = (ng:ℤ)),
          ∀ j : ℤ, HomogA ((ng:ℤ)+2*j)
            ((HahnSeries.single (-(l:ℤ))
              (LaurentPolynomial.T (i:ℤ) * LaurentPolynomial.C h)).coeff j) := by
        intro i l h hh j
        have hsing : (HahnSeries.single (-(l:ℤ))
            (LaurentPolynomial.T (i:ℤ) * LaurentPolynomial.C h)).coeff j =
            if j = -(l:ℤ) then (LaurentPolynomial.T (i:ℤ) * LaurentPolynomial.C h) else 0 := by
          by_cases h : j = -(l:ℤ)
          · simp [HahnSeries.coeff_single, h]
          · simp [HahnSeries.coeff_single, h]
        rw [hsing]
        by_cases hjl : j = -(l:ℤ)
        · rw [if_pos hjl]
          intro r k hk
          have hcoeff : ((LaurentPolynomial.T (i:ℤ) * LaurentPolynomial.C h).coeff r) =
              if i = r then h else 0 := by
            rw [LaurentPolynomial.T_mul, LaurentPolynomial.coeff_C_mul_T]
          rw [hcoeff] at hk
          by_cases hir : i = r
          · rw [if_pos hir] at hk
            have hdeg := hh k hk
            have hdeg' := hdeg
            rw [hir] at hdeg'
            rw [hjl]
            linarith
          · rw [if_neg hir] at hk
            exact absurd hk (by simp)
        · rw [if_neg hjl]
          exact homog_zero _
      have hP_hom : ∀ i k : ℕ, (k : ℤ) + 2*(i:ℤ) ≠ (ng:ℤ) → (P.coeff i) k = 0 := by
        intro i k hk
        exact ((mem_borelLoopGrading_iff F ng P).mp hP) i k (by
          intro hnat
          apply hk
          have h2 : ((k + 2 * i : ℕ) : ℤ) = (ng : ℤ) := by exact_mod_cast hnat
          push_cast at h2
          exact h2)
      have hqfun_deg : ∀ i k l : ℕ, ((qfun i).coeff l) k ≠ 0 →
          (k : ℤ) + 2*(i:ℤ) + 2*(l:ℤ) = (ng:ℤ) := by
        intro i k l hk
        have hcond : ∀ r : ℕ, (r : ℤ) ≠ (ng : ℤ) - 2*(i:ℤ) →
            (E (qfun i)) r = 0 := by
          intro r hr
          have hPr : (P.coeff i) r = 0 := hP_hom i r (by intro h; apply hr; linarith)
          simpa [qfun] using hPr
        have hd := hE_homog_reflect (qfun i) ((ng:ℤ)-2*(i:ℤ)) hcond l k hk
        linarith
      have hterm_hom' : ∀ i ∈ P.support, ∀ l ∈ (qfun i).support, ∀ j : ℤ,
          HomogA ((ng:ℤ)+2*j) ((termSeries i l).coeff j) := by
        intro i hi l hl j
        exact hterm_hom i l ((qfun i).coeff l) (fun k hk => hqfun_deg i k l hk) j
      have hy_hom : ∀ j : ℤ, HomogA ((ng:ℤ)+2*j) (e_y.coeff j) := by
        intro j
        have hinner : ∀ i ∈ P.support, ∀ j : ℤ,
            HomogA ((ng:ℤ)+2*j)
              ((∑ l ∈ (qfun i).support, termSeries i l).coeff j) := by
          intro i hi j
          exact hsum_hom (qfun i).support (fun l => termSeries i l)
            (fun j => (ng:ℤ)+2*j) (fun l hl j => hterm_hom' i hi l hl j) j
        have h := hsum_hom P.support
          (fun i => ∑ l ∈ (qfun i).support, termSeries i l)
          (fun j => (ng:ℤ)+2*j) (fun i hi j => hinner i hi j) j
        simpa [e_y] using h
      have hA_ne : e.coeff j ≠ 0 := by
        intro h0
        apply hk
        rw [h0]
        rfl
      haveI : Nontrivial A := ⟨⟨e.coeff j, 0, hA_ne⟩⟩
      -- denominator leading coefficient and its inverse
      let d : ℕ := den.natDegree
      have hcden_d : den.coeff d = algebraMap ℂ A (cden d) *
          LaurentPolynomial.T ((mg : ℤ) - (d : ℤ)) := hcden' d
      have hden_lead_unit : IsUnit den.leadingCoeff := by
        rw [show den = sp.map (Subalgebra.center ℂ A).val.toRingHom from rfl,
          Polynomial.leadingCoeff_map_of_injective
            (fun a b h => Subtype.ext h) sp]
        exact hsplead.map _
      have hcd_ne : cden d ≠ 0 := by
        intro h0
        have hz : den.coeff d = 0 := by rw [hcden_d, h0]; simp
        have hlead : den.leadingCoeff = 0 := hz
        exact hden_lead_unit.ne_zero hlead
      have hd_mem : d ∈ den.support := by
        rw [Polynomial.mem_support_iff]
        have hne : den.coeff d ≠ 0 := hden_lead_unit.ne_zero
        exact hne
      have hmul_scalar_T : ∀ (c1 c2 : ℂ) (q1 q2 : ℤ),
          (algebraMap ℂ A c1 * LaurentPolynomial.T q1) *
            (algebraMap ℂ A c2 * LaurentPolynomial.T q2) =
          algebraMap ℂ A (c1 * c2) * LaurentPolynomial.T (q1 + q2) := by
        intro c1 c2 q1 q2
        rw [show algebraMap ℂ A c1 = LaurentPolynomial.C (algebraMap ℂ H c1) from rfl,
          show algebraMap ℂ A c2 = LaurentPolynomial.C (algebraMap ℂ H c2) from rfl]
        calc (LaurentPolynomial.C (algebraMap ℂ H c1) * LaurentPolynomial.T q1) *
              (LaurentPolynomial.C (algebraMap ℂ H c2) * LaurentPolynomial.T q2)
            = LaurentPolynomial.C (algebraMap ℂ H c1) *
                (LaurentPolynomial.T q1 *
                  (LaurentPolynomial.C (algebraMap ℂ H c2) * LaurentPolynomial.T q2)) := by
                rw [mul_assoc]
          _ = LaurentPolynomial.C (algebraMap ℂ H c1) *
                ((LaurentPolynomial.T q1 * LaurentPolynomial.C (algebraMap ℂ H c2)) *
                  LaurentPolynomial.T q2) := by rw [mul_assoc]
          _ = LaurentPolynomial.C (algebraMap ℂ H c1) *
                ((LaurentPolynomial.C (algebraMap ℂ H c2) * LaurentPolynomial.T q1) *
                  LaurentPolynomial.T q2) := by rw [LaurentPolynomial.T_mul]
          _ = LaurentPolynomial.C (algebraMap ℂ H c1) *
                (LaurentPolynomial.C (algebraMap ℂ H c2) *
                  (LaurentPolynomial.T q1 * LaurentPolynomial.T q2)) := by rw [mul_assoc]
          _ = (LaurentPolynomial.C (algebraMap ℂ H c1) *
                LaurentPolynomial.C (algebraMap ℂ H c2)) *
                  (LaurentPolynomial.T q1 * LaurentPolynomial.T q2) := by rw [← mul_assoc]
          _ = LaurentPolynomial.C (algebraMap ℂ H c1 * algebraMap ℂ H c2) *
                LaurentPolynomial.T (q1 + q2) := by
                rw [← map_mul, ← LaurentPolynomial.T_add]
          _ = algebraMap ℂ A (c1 * c2) * LaurentPolynomial.T (q1 + q2) := by
                rw [show LaurentPolynomial.C (algebraMap ℂ H c1 * algebraMap ℂ H c2) =
                    LaurentPolynomial.C (algebraMap ℂ H (c1 * c2)) by rw [← map_mul]]
                rfl
      let a_inv : A := algebraMap ℂ A (cden d)⁻¹ *
        LaurentPolynomial.T ((d : ℤ) - (mg : ℤ))
      have ha_d_inv : den.coeff d * a_inv = 1 := by
        have hc_inv : algebraMap ℂ A (cden d * (cden d)⁻¹) = 1 := by
          rw [mul_inv_cancel₀ hcd_ne, map_one]
        have hT_inv : (LaurentPolynomial.T (((mg : ℤ) - (d : ℤ)) + ((d : ℤ) - (mg : ℤ))) : LaurentPolynomial H) = 1 := by
          rw [show ((mg : ℤ) - (d : ℤ)) + ((d : ℤ) - (mg : ℤ)) = 0 by ring,
            LaurentPolynomial.T_zero]
        calc den.coeff d * a_inv
            = (algebraMap ℂ A (cden d) * LaurentPolynomial.T ((mg : ℤ) - (d : ℤ))) *
                (algebraMap ℂ A (cden d)⁻¹ * LaurentPolynomial.T ((d : ℤ) - (mg : ℤ))) := by
                rw [hcden_d]
          _ = 1 := by
                rw [hmul_scalar_T, hc_inv, hT_inv, mul_one]
      have hinv_d : a_inv * den.coeff d = 1 := by
        have hc_inv : algebraMap ℂ A ((cden d)⁻¹ * cden d) = 1 := by
          rw [inv_mul_cancel₀ hcd_ne, map_one]
        have hT_inv : (LaurentPolynomial.T (((d : ℤ) - (mg : ℤ)) + ((mg : ℤ) - (d : ℤ))) : LaurentPolynomial H) = 1 := by
          rw [show ((d : ℤ) - (mg : ℤ)) + ((mg : ℤ) - (d : ℤ)) = 0 by ring,
            LaurentPolynomial.T_zero]
        calc a_inv * den.coeff d
            = (algebraMap ℂ A (cden d)⁻¹ * LaurentPolynomial.T ((d : ℤ) - (mg : ℤ))) *
                (algebraMap ℂ A (cden d) * LaurentPolynomial.T ((mg : ℤ) - (d : ℤ))) := by
                rw [hcden_d]
          _ = 1 := by
                rw [hmul_scalar_T, hc_inv, hT_inv, mul_one]
      -- solve by division and identify with e
      let a0 : Loc := Localization.mk 1 s ⊗ₜ[MvPolynomial Bool ℂ] P
      have he_a0 : CenterInverseLambdaExpansion F a0 e := by simpa [a0] using he
      have hden_eq_y : den.eval₂ ev (localizedLambda F) * a0 =
          (1 : K) ⊗ₜ[MvPolynomial Bool ℂ] P := by
        rw [hdenval, IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) K Loc]
        have hmap := Algebra.TensorProduct.algebraMap_apply (R := MvPolynomial Bool ℂ)
          (S := K) (A := K) (B := B)
          (algebraMap (MvPolynomial Bool ℂ) K (s : MvPolynomial Bool ℂ))
        rw [hmap]
        simp only [Algebra.algebraMap_self_apply]
        dsimp [a0]
        rw [Algebra.TensorProduct.tmul_mul_tmul, hmk_self]
        simp
      obtain ⟨g, hg_eq⟩ := laurentSeries_exists_divide sp hsplead e_y
      have hg_eq' : ∀ n : ℤ, den.sum (fun k a => a * g.coeff (n + (k : ℤ))) =
          e_y.coeff n := by
        intro n
        simpa [den] using hg_eq n
      have he_g : CenterInverseLambdaExpansion F a0 g :=
        centerInverseLambdaExpansion_divide F sp ((1 : K) ⊗ₜ[MvPolynomial Bool ℂ] P)
          a0 e_y g hsplead hdenunit hden_eq_y he_y hg_eq'
      have he_eq : e = g := centerInverseLambdaExpansion_unique F a0 e g he_a0 he_g
      -- recurrence and homogeneity of g
      have hg_hom : ∀ j : ℤ, HomogA (C + 2*j) (g.coeff j) := by
        rcases Set.eq_empty_or_nonempty g.support with hempty | hne
        · intro j
          have hzero : g.coeff j = 0 := by
            by_contra h0
            have hmem : j ∈ g.support := (HahnSeries.mem_support g j).mpr h0
            rw [hempty] at hmem
            exact hmem
          rw [hzero]
          exact homog_zero _
        · obtain ⟨j0, hj0⟩ := (HahnSeries.isPWO_support g).exists_minimal hne
          have hmin : ∀ y ∈ g.support, j0 ≤ y := by
            intro y hy
            by_cases h : j0 ≤ y
            · exact h
            · have hy_lt : y < j0 := lt_of_not_ge h
              exact absurd (hj0.2 hy (le_of_lt hy_lt)) h
          have hzero_below : ∀ y : ℤ, y < j0 → g.coeff y = 0 := by
            intro y hy
            by_contra h0
            exact (not_lt_of_ge (hmin y ((HahnSeries.mem_support g y).mpr h0))) hy
          have hdeg_eq_ng : (ng : ℤ) = C + 2 * (mg : ℤ) := by omega
          have hmainj : ∀ t : ℕ, ∀ j : ℤ, j = j0 + (t : ℤ) →
              HomogA (C + 2*j) (g.coeff j) := by
            intro t
            induction t using Nat.strong_induction_on with
            | ind t ih =>
              intro j hj
              let d0 : ℤ := C + 2*j + 2*(mg:ℤ) - 2*(d:ℤ)
              have hRHS_hom : HomogA d0
                  (e_y.coeff (j - (d:ℤ)) -
                    ∑ k ∈ den.support.erase d,
                      den.coeff k * g.coeff (j - (d:ℤ) + (k:ℤ))) := by
                have he_y_hom : HomogA d0 (e_y.coeff (j - (d:ℤ))) := by
                  have h0 := hy_hom (j - (d:ℤ))
                  have hdeg0 : (ng : ℤ) + 2 * (j - (d : ℤ)) = d0 := by
                    dsimp [d0]; omega
                  rwa [hdeg0] at h0
                have hterm_k : ∀ k ∈ den.support.erase d,
                    HomogA d0 (den.coeff k * g.coeff (j - (d:ℤ) + (k:ℤ))) := by
                  intro k hk
                  have hk_mem : k ∈ den.support := (Finset.mem_erase.mp hk).2
                  have hk_ne : k ≠ d := (Finset.mem_erase.mp hk).1
                  have hk_le : k ≤ d := by
                    by_contra hgt
                    have hzero : den.coeff k = 0 :=
                      Polynomial.coeff_eq_zero_of_natDegree_lt
                        (show den.natDegree < k by omega)
                    exact (Polynomial.mem_support_iff.mp hk_mem) hzero
                  have hk_lt : k < d := lt_of_le_of_ne hk_le hk_ne
                  have hjlt : j - (d:ℤ) + (k:ℤ) < j := by omega
                  let j' : ℤ := j - (d:ℤ) + (k:ℤ)
                  have hg' : HomogA (C + 2*j') (g.coeff j') := by
                    by_cases hlt : j' < j0
                    · rw [hzero_below j' hlt]
                      exact homog_zero _
                    · have hge : j0 ≤ j' := by omega
                      let s : ℕ := (j' - j0).toNat
                      have hs_eq : j' = j0 + (s:ℤ) := by
                        dsimp [s]
                        have hcast : ((j' - j0).toNat : ℤ) = j' - j0 :=
                          Int.toNat_of_nonneg (by omega)
                        omega
                      have hs_lt : s < t := by
                        dsimp [s]
                        have hcast : ((j' - j0).toNat : ℤ) = j' - j0 :=
                          Int.toNat_of_nonneg (by omega)
                        omega
                      exact ih s hs_lt j' hs_eq
                  have hm := hmul_mono (cden k) ((mg:ℤ)-(k:ℤ))
                    (C + 2*j') (g.coeff j') hg'
                  have hrew : den.coeff k * g.coeff j' =
                      (algebraMap ℂ A (cden k) * LaurentPolynomial.T ((mg:ℤ)-(k:ℤ))) *
                        g.coeff j' := by rw [hcden' k]
                  rw [hrew]
                  have hdeg2 : C + 2*j' + 2*((mg:ℤ)-(k:ℤ)) = d0 := by
                    dsimp [j', d0]; omega
                  rwa [hdeg2] at hm
                have hsum_den : HomogA d0
                    (∑ k ∈ den.support.erase d,
                      den.coeff k * g.coeff (j - (d:ℤ) + (k:ℤ))) := by
                  classical
                  have aux : ∀ S : Finset ℕ,
                      (∀ k ∈ S, HomogA d0
                        (den.coeff k * g.coeff (j - (d:ℤ) + (k:ℤ)))) →
                      HomogA d0 (∑ k ∈ S,
                        den.coeff k * g.coeff (j - (d:ℤ) + (k:ℤ))) := by
                    intro S
                    induction S using Finset.induction_on with
                    | empty =>
                      intro _
                      simpa using homog_zero d0
                    | insert a S haS ihS =>
                      intro hS
                      rw [Finset.sum_insert haS]
                      exact homog_add (hS a (Finset.mem_insert_self a S))
                        (ihS (fun k hk => hS k (Finset.mem_insert_of_mem hk)))
                  exact aux (den.support.erase d) hterm_k
                exact homog_sub he_y_hom hsum_den
              have hrec : den.coeff d * g.coeff j =
                  e_y.coeff (j - (d:ℤ)) -
                    ∑ k ∈ den.support.erase d,
                      den.coeff k * g.coeff (j - (d:ℤ) + (k:ℤ)) := by
                have h1 := hg_eq' (j - (d:ℤ))
                rw [Polynomial.sum_def] at h1
                rw [show (∑ n ∈ den.support,
                    (fun k a => a * g.coeff (j - (d:ℤ) + (k:ℤ))) n (den.coeff n)) =
                    den.coeff d * g.coeff j +
                      ∑ k ∈ den.support.erase d,
                        den.coeff k * g.coeff (j - (d:ℤ) + (k:ℤ)) by
                  rw [← Finset.add_sum_erase den.support
                    (fun k => den.coeff k * g.coeff (j - (d:ℤ) + (k:ℤ))) hd_mem]
                  congr 1
                  have hidx : j - (d:ℤ) + (d:ℤ) = j := by ring
                  rw [hidx]] at h1
                exact (eq_sub_iff_add_eq).mpr h1
              have hg_j : HomogA (C + 2*j) (g.coeff j) := by
                let hRHS : A := e_y.coeff (j - (d:ℤ)) -
                  ∑ k ∈ den.support.erase d,
                    den.coeff k * g.coeff (j - (d:ℤ) + (k:ℤ))
                have hRHS_hom' : HomogA d0 hRHS := by
                  change HomogA d0 (e_y.coeff (j - (d:ℤ)) -
                    ∑ k ∈ den.support.erase d,
                      den.coeff k * g.coeff (j - (d:ℤ) + (k:ℤ)))
                  exact hRHS_hom
                have heq : g.coeff j = a_inv * hRHS := by
                  calc g.coeff j = 1 * g.coeff j := (one_mul _).symm
                    _ = (a_inv * den.coeff d) * g.coeff j := by rw [hinv_d]
                    _ = a_inv * (den.coeff d * g.coeff j) := by rw [mul_assoc]
                    _ = a_inv * (e_y.coeff (j - (d:ℤ)) -
                          ∑ k ∈ den.support.erase d,
                            den.coeff k * g.coeff (j - (d:ℤ) + (k:ℤ))) := by rw [hrec]
                    _ = a_inv * hRHS := rfl
                rw [heq]
                have hm := hmul_mono (cden d)⁻¹ ((d:ℤ)-(mg:ℤ)) d0 hRHS hRHS_hom'
                have hfinal : d0 + 2*((d:ℤ)-(mg:ℤ)) = C + 2*j := by
                  dsimp [d0]; omega
                have hm' : HomogA (C + 2*j)
                    ((algebraMap ℂ A (cden d)⁻¹ * LaurentPolynomial.T ((d:ℤ)-(mg:ℤ))) * hRHS) := by
                  rwa [hfinal] at hm
                simpa [a_inv] using hm'
              exact hg_j
          intro j
          by_cases hlt : j < j0
          · rw [hzero_below j hlt]
            exact homog_zero _
          · have hge : j0 ≤ j := by omega
            let t : ℕ := (j - j0).toNat
            have ht : j = j0 + (t : ℤ) := by
              dsimp [t]
              have hcast : ((j - j0).toNat : ℤ) = j - j0 :=
                Int.toNat_of_nonneg (by omega)
              omega
            exact hmainj t j ht
      rw [he_eq] at hk
      have hfinal := hg_hom j mj k hk
      linarith
    | zero =>
      intro e he j mj k hk
      have he0 : e = 0 :=
        centerInverseLambdaExpansion_unique F 0 e 0 he (centerInverseLambdaExpansion_zero F)
      subst he0
      simp at hk
    | add y z hy hz ihy ihz =>
      intro e he j mj k hk
      obtain ⟨ey, hey⟩ := exists_centerInverseLambdaExpansion F y
      obtain ⟨ez, hez⟩ := exists_centerInverseLambdaExpansion F z
      have hsum := centerInverseLambdaExpansion_add_smul F y z ey ez 1 hey hez
      have hsum' : CenterInverseLambdaExpansion F (y + z) (ey + ez) := by simpa using hsum
      have he_eq : e = ey + ez := centerInverseLambdaExpansion_unique F (y + z) e (ey + ez) he hsum'
      subst he_eq
      have hcoeff_sum : (((ey + ez).coeff j).coeff mj) k =
          ((ey.coeff j).coeff mj) k + ((ez.coeff j).coeff mj) k := by
        rw [HahnSeries.coeff_add, hcoeff_add_A]
        rfl
      rw [hcoeff_sum] at hk
      by_cases hy0 : ((ey.coeff j).coeff mj) k = 0
      · have hz_ne : ((ez.coeff j).coeff mj) k ≠ 0 := by
          intro hz0; apply hk; rw [hy0, hz0, add_zero]
        exact ihz ez hez j mj k hz_ne
      · exact ihy ey hey j mj k hy0
    | smul c y hy ihy =>
      intro e he j mj k hk
      obtain ⟨ey, hey⟩ := exists_centerInverseLambdaExpansion F y
      have hsum := centerInverseLambdaExpansion_add_smul F 0 y 0 ey c
        (centerInverseLambdaExpansion_zero F) hey
      have hsum' : CenterInverseLambdaExpansion F (c • y) (c • ey) := by
        simpa using hsum
      have he_eq : e = c • ey := centerInverseLambdaExpansion_unique F (c • y) e (c • ey) he hsum'
      subst he_eq
      have hcoeff_smul : (((c • ey).coeff j).coeff mj) k =
          c • (((ey.coeff j).coeff mj) k) := by
        rw [HahnSeries.coeff_smul, AddMonoidAlgebra.coeff_smul]
        rfl
      rw [hcoeff_smul] at hk
      have hey_ne : ((ey.coeff j).coeff mj) k ≠ 0 := by
        intro h0; apply hk; rw [h0, smul_zero]
      exact ihy ey hey j mj k hey_ne
  exact hmain x hx e he

end HodgeAtoms
