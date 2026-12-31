module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_expansion_at_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_evaluation
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.stage_family
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.truncation
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.word_term
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.finite_sources
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.term_vanish
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.index_sum
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.supercomm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_expansion_at_zero.api
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient.terms.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.super_monomials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.finite_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import TauCeti.Algebra.Polynomial.Laurent.Basic

public section

open scoped Classical TensorProduct

namespace HodgeAtoms

open QRR

private theorem superMonomial_single_one {B R : Type} [LinearOrder B] [Ring R] [Algebra ℂ R] (y : B → R)
    (b : B) : superMonomial y (Finsupp.single b 1) = y b := by
  have h := superMonomial_add_single_of_le y 0 b fun j hj => absurd rfl hj
  rwa [zero_add, superMonomial_zero, mul_one] at h

section

variable {ΓZ J Lam H I : Type} [AddCommMonoid ΓZ] [LinearOrder J] [AddCommGroup Lam] [Ring H]
    [Algebra ℂ H] [Fintype I] [LinearOrder I] (degx : J → ℤ) (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (α : I ×ₗ (ℕ ×ₗ ℤ) → TwistSeries (familyTwist degx (effMonomialCone Eff) hEff))
    (u : ΓZ → TwistSeries (familyTwist degx (effMonomialCone Eff) hEff)) (hu0 : u 0 = 1)
    (corr : ∀ m : ℕ, ΓZ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (φdual : I → H) (eul : LaurentPolynomial H)

include hu0 in
/-- At a nonnegative power of `z` only the monomials of degree at most one contribute. -/
theorem finsum_substitution_of_nonneg (s : Lam × (J →₀ ℕ)) (P : ℕ) (a : ℤ) :
    ∑ᶠ x : ΓZ × ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ), (u x.1 * superMonomial α x.2).coeff s •
        (twistedBigJCoefficient φ deg φdual eul corr x.1 x.2 (P : ℤ)).coeff a =
      (if s = 0 ∧ P = 1 ∧ a = 0 then 1 else 0) +
        ∑ i, (α (toLex (i, toLex (P, a)))).coeff s • φ i := by
  let sg : I → ΓZ × ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) :=
    fun i => (0, Finsupp.single (toLex (i, toLex (P, a))) 1)
  have hsg : Function.Injective sg := by
    intro i i' h
    have h' := (Prod.ext_iff.mp h).2
    have h2 := (Finsupp.single_left_injective one_ne_zero) h'
    exact (Prod.ext_iff.mp (toLex.injective h2)).1
  have h0 : (0, 0) ∉ Finset.univ.image sg := by
    intro h
    obtain ⟨i, -, h⟩ := Finset.mem_image.mp h
    exact Finsupp.single_ne_zero.mpr one_ne_zero (Prod.ext_iff.mp h).2
  rw [finsum_eq_sum_of_support_subset (s := insert (0, 0) (Finset.univ.image sg)),
    Finset.sum_insert h0, Finset.sum_image fun _ _ _ _ h => hsg h]
  · congr 1
    · have hone : (1 : LaurentPolynomial H).coeff a = if a = 0 then 1 else 0 := by
        rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        exact if_congr eq_comm rfl rfl
      rw [hu0, superMonomial_zero, mul_one, TwistSeries.coeff_one,
        twistedBigJCoefficient_of_nonneg _ _ _ _ _ _ _ _ (Int.natCast_nonneg P)]
      simp only [Finsupp.support_zero, Finset.sum_empty, add_zero, true_and]
      by_cases hs : s = 0
      · by_cases hP : P = 1
        · subst hP
          by_cases ha : a = 0
          · subst ha
            simp only [hs, hone, Nat.cast_one, if_true, one_smul, and_self]
          · simp only [hs, hone, ha, Nat.cast_one, if_true, if_false, one_smul, and_false]
        · have : (P : ℤ) ≠ 1 := by exact_mod_cast hP
          simp [hP, this]
      · simp [hs]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hc : ((if (0 : ΓZ) = 0 ∧
            Finsupp.single (toLex (i, toLex (P, a)) : I ×ₗ (ℕ ×ₗ ℤ)) 1 = (0 : _ →₀ ℕ) ∧
            (P : ℤ) = 1 then 1 else 0 : LaurentPolynomial H)) = 0 :=
        ite_eq_right fun h => Finsupp.single_ne_zero.mpr one_ne_zero h.2.1
      dsimp only [sg]
      rw [hu0, one_mul, superMonomial_single_one,
        twistedBigJCoefficient_of_nonneg _ _ _ _ _ _ _ _ (Int.natCast_nonneg P), hc, zero_add,
        Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sum_singleton,
        ite_eq_left ⟨rfl, rfl, rfl⟩, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single]
      exact congrArg _ Finsupp.single_eq_same
  · rintro ⟨d, m⟩ hx
    by_contra hn
    refine hx ?_
    have h1 : ¬ (d = 0 ∧ m = 0 ∧ (P : ℤ) = 1) := by
      rintro ⟨rfl, rfl, -⟩
      exact hn (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
    dsimp only
    rw [twistedBigJCoefficient_of_nonneg _ _ _ _ _ _ _ _ (Int.natCast_nonneg P),
      ite_eq_right h1, zero_add, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_zero, smul_zero]
    intro b _
    by_cases hb : d = 0 ∧ m = Finsupp.single b 1 ∧ (P : ℤ) = ((ofLex (ofLex b).2).1 : ℤ)
    · rw [ite_eq_left hb, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
      refine Finsupp.single_eq_of_ne fun ha => hn ?_
      refine Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(ofLex b).1, Finset.mem_univ _, ?_⟩))
      obtain ⟨rfl, rfl, hP⟩ := hb
      have hP' : P = (ofLex (ofLex b).2).1 := by exact_mod_cast hP
      subst hP' ha
      rfl
    · rw [ite_eq_right hb]
      rfl

end

/-- The bridge from the twisted cone to the substitution kernel. Let a compatible family of stages
be the twisted J-function of its input, and let `e d m` be its coefficients, series in `1/λ` whose
coefficients are Laurent polynomials in `z`. Then the coefficient of `e` at a lattice class, a bulk
monomial, a power of `λ` and a power of `z` is the finite sum over the curve classes and the
monomials in the coordinates of the input of the coefficient of the substituted input series times
the coefficient of the twisted big J-function. -/
theorem conePoint_coeff_eq_substitution {ΓZ Γ J Lam H I : Type} [AddCommMonoid ΓZ]
    [AddCommMonoid Γ] [LinearOrder J] [AddCommGroup Lam] [Ring H] [Algebra ℂ H] [Fintype I]
    [LinearOrder I] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (coord : Γ →+ Lam) (hcoord : ∀ d, coord d ∈ Eff) (hfib : ∀ l, {d | coord d = l}.Finite)
    (hcoord0 : ∀ d, coord d = 0 → d = 0) (hω : ∀ n : ℕ, {d | ω d < n}.Finite)
    (hpos : ∀ n, {j | pos j ≤ n}.Finite) (hωadd : ∀ d e, ω (d + e) = ω d + ω e)
    (degΓ : Γ →+ ℤ) (hdeg : ∀ d, Even (degΓ d)) (emb : ΓZ →+ Γ)
    (hemb : ∀ l, {d | coord (emb d) = l}.Finite)
    (corr : ∀ m : ℕ, ΓZ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (hpsi : ∀ q d, ∃ B : ℤ, ∀ x b, B < ∑ j, (b j : ℤ) → corr q d x b = 0)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (φdual : I → H) (eul : LaurentPolynomial H)
    (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H)
    (hdual : ∀ i c, TauCeti.laurentTensorCoeff ℂ H (dualClass i) c =
      (LaurentPolynomial.C (φdual i) * eul).coeff c)
    (hunit : ∀ i, φ.repr 1 i ≠ 0 → Even (deg i))
    (e : Γ → (J →₀ ℕ) → LaurentSeries (LaurentPolynomial H))
    (hefin : ∀ d m k, {c : ℤ | ((e d m).coeff (-c)).coeff k ≠ 0}.Finite)
    (hepar : ∀ d m c k i, φ.repr (((e d m).coeff c).coeff k) i ≠ 0 →
      (Odd (deg i) ↔ Odd (m.sum fun j k => (k : ℤ) * degx j)))
    (f τ : ∀ n, EulerLoopStage ω degx pos H n)
    (hf : HasInverseLambdaStageCoefficients ω degx pos e f)
    (hτc : ∀ n, eulerLoopTransition ω degx pos H n (τ (n + 1)) = τ n) (hτ0 : τ 0 = 0)
    (hτ : ∀ (n : ℕ) (k : ℤ), eulerLoopCoeff ω degx pos H n k (τ n) =
      if 0 ≤ k then eulerLoopCoeff ω degx pos H n k
        (f n - (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] (1 : H))
      else 0)
    (hJ : ∀ n, eulerJStage degΓ ω degx pos emb corr φ deg dualClass (fun _ => 1) n (τ n) = f n)
    (α : I ×ₗ (ℕ ×ₗ ℤ) → TwistSeries (familyTwist degx (effMonomialCone Eff) hEff))
    (hα : ∀ i k c s, (α (toLex (i, toLex (k, c)))).coeff s =
      if s ∈ (familyTwist degx (effMonomialCone Eff) hEff).K ∧
          (familyTwist degx (effMonomialCone Eff) hEff).good s then
        ∑ d ∈ (hfib s.1).toFinset, φ.repr (((e d s.2).coeff (-c)).coeff (k : ℤ) -
          if d = 0 ∧ s.2 = 0 ∧ k = 1 ∧ c = 0 then 1 else 0) i else 0)
    (hα0 : ∀ b, (α b).coeff 0 = 0)
    (u : ΓZ → TwistSeries (familyTwist degx (effMonomialCone Eff) hEff))
    (hu : ∀ d s, (u d).coeff s = if s = (coord (emb d), 0) then 1 else 0)
    (s : Lam × (J →₀ ℕ)) (hs : s ∈ (familyTwist degx (effMonomialCone Eff) hEff).K ∧
      (familyTwist degx (effMonomialCone Eff) hEff).good s) (p a : ℤ) :
    ∑ d ∈ (hfib s.1).toFinset, ((e d s.2).coeff (-a)).coeff p =
      ∑ᶠ x : ΓZ × ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ), (u x.1 * superMonomial α x.2).coeff s •
        (twistedBigJCoefficient φ deg φdual eul corr x.1 x.2 p).coeff a := by
  have hu0 : u 0 = 1 := TwistSeries.ext (funext fun s => by
    rw [hu, TwistSeries.coeff_one, map_zero, map_zero]; congr 1)
  -- the correction by the unit
  have hunitsum : ∀ (s : Lam × (J →₀ ℕ)) (k : ℕ) (c : ℤ),
      ∑ d ∈ (hfib s.1).toFinset, (if d = 0 ∧ s.2 = 0 ∧ k = 1 ∧ c = 0 then (1 : H) else 0) =
        if s = 0 ∧ k = 1 ∧ c = 0 then 1 else 0 := by
    intro s k c
    by_cases h : s = 0 ∧ k = 1 ∧ c = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h
      rw [Finset.sum_eq_single_of_mem 0 ((hfib _).mem_toFinset.mpr (map_zero coord))]
      · simp
      · intro d _ hd
        exact ite_eq_right fun h => hd h.1
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun d hd => ite_eq_right ?_
      rintro ⟨rfl, h2, h3⟩
      have h1 : coord 0 = s.1 := (hfib _).mem_toFinset.mp hd
      rw [map_zero] at h1
      exact h ⟨Prod.ext h1.symm h2, h3⟩
  rcases le_or_gt 0 p with hp | hp
  · obtain ⟨P, rfl⟩ := Int.eq_ofNat_of_zero_le hp
    refine Eq.trans ?_ (finsum_substitution_of_nonneg degx Eff hEff α u hu0 corr φ deg φdual eul
      s P a).symm
    have h1 : ∀ i, (α (toLex (i, toLex (P, a)))).coeff s • φ i =
        φ.repr (∑ d ∈ (hfib s.1).toFinset, (((e d s.2).coeff (-a)).coeff (P : ℤ) -
          if d = 0 ∧ s.2 = 0 ∧ P = 1 ∧ a = 0 then 1 else 0)) i • φ i := by
      intro i
      rw [hα, ite_eq_left hs, map_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_congr rfl fun i _ => h1 i, φ.sum_repr, Finset.sum_sub_distrib, hunitsum]
    exact (add_sub_cancel _ _).symm
  · obtain ⟨Θ, hΘm, hΘv, hΘ⟩ := exists_stageEvaluation ω degx pos Eff hEff coord hcoord hfib
    obtain ⟨A, iA, iA', π, ψ, hψ, hπ⟩ := TwistSeries.exists_truncation
      (familyTwist degx (effMonomialCone Eff) hEff) s
    obtain ⟨n, hn⟩ := exists_stage_truncation s ω degx pos Θ hΘ π hπ
    obtain ⟨Ξ, hΞ⟩ := hn n le_rfl
    have hΞ' : ∀ x, Ξ (Ideal.Quotient.mk (novikovFiltration ω degx pos n) x) =
        AddMonoidAlgebra.mapAlgHom ℤ π (Θ x) := fun x => LaurentPolynomial.ext fun a => hΞ x a
    have hmon : ∀ (a : ℤ) (d : Γ),
        Ξ (Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx a d)) =
          LaurentPolynomial.C (π (familySeries degx (effMonomialCone Eff) hEff
            fun s => if s = (coord d, 0) then 1 else 0)) * LaurentPolynomial.T a := by
      intro a d
      rw [hΞ', hΘm, map_mul, LaurentPolynomial.mapAlgHom_C, LaurentPolynomial.mapAlgHom_T]
    have hvar : ∀ j : J,
        Ξ (Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyVar Γ degx j)) =
          LaurentPolynomial.C (π (familySeries degx (effMonomialCone Eff) hEff
            fun s => if s = (0, Finsupp.single j 1) then 1 else 0)) := by
      intro j
      rw [hΞ', hΘv, LaurentPolynomial.mapAlgHom_C]
    -- the coordinates of the family and of its input
    have hF : ∀ (k c : ℤ) (i : I), (Ξ ((φ.baseChange (EulerStage ω degx pos n)).repr
        (eulerLoopCoeff ω degx pos H n k (f n)) i)).coeff c =
          π (familySeries degx (effMonomialCone Eff) hEff fun s' =>
            ∑ d ∈ (hfib s'.1).toFinset, φ.repr (((e d s'.2).coeff (-c)).coeff k) i) := by
      intro k c i
      rw [((hasInverseLambdaStageCoefficients_iff ω degx pos e f).mp hf).2 n k]
      exact stageTruncation_family_coeff ω degx pos Eff hEff coord hcoord hfib hω hpos s π hπ n Ξ
        hmon hvar φ (fun p a => ((e p.1 p.2).coeff (-a)).coeff k) (fun p => hefin p.1 p.2 k) i c
    have hU : ∀ (k : ℤ) (i : I), (φ.baseChange (EulerStage ω degx pos n)).repr
        (eulerLoopCoeff ω degx pos H n k ((HahnSeries.single 1 1 :
          LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] (1 : H))) i =
        if k = 1 then φ.repr 1 i • 1 else 0 := by
      intro k i
      rw [eulerLoopCoeff_def, LinearMap.rTensor_tmul, Module.Basis.baseChange_repr_tmul]
      change φ.repr 1 i • (HahnSeries.single 1 1 : LaurentSeries (EulerStage ω degx pos n)).coeff k
        = _
      by_cases hk : k = 1
      · rw [ite_eq_left hk, hk, HahnSeries.coeff_single_same]
      · rw [ite_eq_right hk, HahnSeries.coeff_single_of_ne hk, smul_zero]
    have hUc : ∀ (k : ℕ) (c : ℤ) (i : I), (Ξ (if (k : ℤ) = 1 then φ.repr 1 i • 1 else 0)).coeff c =
        π ((if k = 1 ∧ c = 0 then φ.repr 1 i else 0) • 1) := by
      intro k c i
      by_cases hk : k = 1
      · rw [ite_eq_left (by exact_mod_cast hk), map_smul, map_one Ξ, AddMonoidAlgebra.coeff_smul_apply,
          AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        by_cases hc : c = 0
        · rw [ite_eq_left hc.symm, ite_eq_left ⟨hk, hc⟩, map_smul, map_one π]
        · rw [ite_eq_right (Ne.symm hc), ite_eq_right fun h => hc h.2, smul_zero, zero_smul,
            map_zero]
      · rw [ite_eq_right (by exact_mod_cast hk), ite_eq_right fun h => hk h.1, zero_smul, map_zero,
          map_zero]
        rfl
    have hτα : ∀ (i : I) (k : ℕ) (c : ℤ), (Ξ ((φ.baseChange (EulerStage ω degx pos n)).repr
        (eulerLoopCoeff ω degx pos H n (k : ℤ) (τ n)) i)).coeff c =
          π (α (toLex (i, toLex (k, c)))) := by
      intro i k c
      rw [hτ, ite_eq_left (Int.natCast_nonneg k), map_sub, map_sub, Finsupp.sub_apply, map_sub,
        AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hF, hU, hUc, ← map_sub]
      refine congrArg π (TwistSeries.ext (funext fun s' => ?_))
      rw [sub_eq_add_neg, TwistSeries.coeff_add, TwistSeries.coeff_neg, TwistSeries.coeff_smul,
        TwistSeries.coeff_one, familySeries_coeff, hα]
      by_cases hs' : s' ∈ (familyTwist degx (effMonomialCone Eff) hEff).K ∧
          (familyTwist degx (effMonomialCone Eff) hEff).good s'
      · rw [ite_eq_left hs', ite_eq_left hs']
        have h1 := congrArg (fun x => φ.repr x i) (hunitsum s' k c)
        simp only [map_sum, Finsupp.finsetSum_apply] at h1
        simp only [map_sub, Finsupp.sub_apply, Finset.sum_sub_distrib, h1]
        rw [← sub_eq_add_neg]
        congr 1
        by_cases h0 : s' = 0 <;> by_cases hk : k = 1 ∧ c = 0 <;> simp [h0, hk]
      · have h0 : s' ≠ 0 := by
          rintro rfl
          exact hs' ⟨AddSubmonoid.zero_mem _, TwistData.good_zero _⟩
        rw [ite_eq_right hs', ite_eq_right hs', ite_eq_right h0, mul_zero, neg_zero, add_zero]
    have hpar : ∀ i (k : ℕ) (r : ℤ), eulerStageTwist ω degx pos degΓ r n
        ((φ.baseChange (EulerStage ω degx pos n)).repr
          (eulerLoopCoeff ω degx pos H n (k : ℤ) (τ n)) i) =
        (if Odd r ∧ Odd (deg i) then (-1 : ℂ) else 1) •
          (φ.baseChange (EulerStage ω degx pos n)).repr
            (eulerLoopCoeff ω degx pos H n (k : ℤ) (τ n)) i := by
      intro i k r
      have h1 : eulerStageTwist ω degx pos degΓ r n
          ((φ.baseChange (EulerStage ω degx pos n)).repr
            (eulerLoopCoeff ω degx pos H n (k : ℤ) (f n)) i) =
          (if Odd r ∧ Odd (deg i) then (-1 : ℂ) else 1) •
            (φ.baseChange (EulerStage ω degx pos n)).repr
              (eulerLoopCoeff ω degx pos H n (k : ℤ) (f n)) i := by
        rw [((hasInverseLambdaStageCoefficients_iff ω degx pos e f).mp hf).2 n k]
        have h := eulerStageTwist_family_coeff ω degx pos hω hpos degΓ hdeg n φ
          (fun p a => ((e p.1 p.2).coeff (-a)).coeff (k : ℤ)) (fun p => hefin p.1 p.2 k) i
          (deg i : ℤ) (fun p a h => by
            rw [Int.odd_coe_nat]
            exact hepar p.1 p.2 (-a) k i h) r
        simp only [Int.odd_coe_nat] at h
        exact h
      have h2 : eulerStageTwist ω degx pos degΓ r n
          (if (k : ℤ) = 1 then φ.repr 1 i • 1 else 0) =
          (if Odd r ∧ Odd (deg i) then (-1 : ℂ) else 1) •
            (if (k : ℤ) = 1 then φ.repr 1 i • (1 : EulerStage ω degx pos n) else 0) := by
        by_cases hi : φ.repr 1 i = 0
        · simp [hi]
        · have hs1 : ¬ (Odd r ∧ Odd (deg i)) :=
            fun h => Nat.not_odd_iff_even.mpr (hunit i hi) h.2
          rw [ite_eq_right hs1, one_smul]
          by_cases hk : (k : ℤ) = 1
          · rw [ite_eq_left hk, map_smul, map_one (eulerStageTwist ω degx pos degΓ r n)]
          · rw [ite_eq_right hk, map_zero]
      rw [hτ, ite_eq_left (Int.natCast_nonneg k), map_sub, map_sub, Finsupp.sub_apply, map_sub, hU,
        h1, h2, smul_sub]
    have hcomm : ∀ b b', π (α b) * π (α b') =
        superSwapSign (fun b : I ×ₗ (ℕ ×ₗ ℤ) => (deg (ofLex b).1 : ℤ)) b b' •
          (π (α b') * π (α b)) := by
      have hαpar : ∀ b p, (α b).coeff p ≠ 0 → (Odd (deg (ofLex b).1 : ℤ) ↔
          Odd (p.2.sum fun j n => (n : ℤ) * degx j)) := by
        intro b p hbp
        have hbp' := hα (ofLex b).1 (ofLex (ofLex b).2).1 (ofLex (ofLex b).2).2 p
        change (α b).coeff p = _ at hbp'
        rw [hbp'] at hbp
        obtain ⟨-, hbp⟩ := ite_ne_right_iff.mp hbp
        obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbp
        rw [map_sub, Finsupp.sub_apply] at hd
        rw [Int.odd_coe_nat]
        by_cases h1 : φ.repr (((e d p.2).coeff (-(ofLex (ofLex b).2).2)).coeff
            ((ofLex (ofLex b).2).1 : ℤ)) (ofLex b).1 = 0
        · rw [h1, zero_sub, neg_ne_zero] at hd
          by_cases h2 : d = 0 ∧ p.2 = 0 ∧ (ofLex (ofLex b).2).1 = 1 ∧ (ofLex (ofLex b).2).2 = 0
          · rw [ite_eq_left h2] at hd
            rw [h2.2.1, Finsupp.sum_zero_index]
            exact iff_of_false (Nat.not_odd_iff_even.mpr (hunit _ hd)) (by decide)
          · rw [ite_eq_right h2, map_zero] at hd
            exact absurd rfl hd
        · exact hepar _ _ _ _ _ h1
      intro b b'
      rw [← map_mul π, familyTwist_mul_eq_superSwapSign degx _ hEff
        (fun b : I ×ₗ (ℕ ×ₗ ℤ) => (deg (ofLex b).1 : ℤ)) b b' (α b) (α b') (hαpar b) (hαpar b'),
        map_smul, map_mul π]
    have hπmon : ∀ (d : ΓZ) (m : (I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ),
        ψ (π (u d) * superMonomial (fun b => π (α b)) m) =
          (u d * superMonomial α m).coeff s := by
      intro d m
      rw [← hψ, map_mul π, superMonomial_def, superMonomial_def, map_list_prod π, List.map_map]
      rfl
    -- compare the coordinates
    refine φ.repr.injective (Finsupp.ext fun i₀ => ?_)
    let EV : EulerStage ω degx pos n ⊗[ℂ] H →+ ℂ := AddMonoidHom.mk'
      (fun X => ψ ((Ξ ((φ.baseChange (EulerStage ω degx pos n)).repr X i₀)).coeff a))
      (fun X Y => by rw [map_add, Finsupp.add_apply, map_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, map_add])
    have hEV : φ.repr (∑ d ∈ (hfib s.1).toFinset, ((e d s.2).coeff (-a)).coeff p) i₀ =
        EV (eulerLoopCoeff ω degx pos H n p (f n)) := by
      change _ = ψ _
      rw [hF, hψ, familySeries_coeff, ite_eq_left hs, map_sum, Finsupp.finsetSum_apply]
    obtain ⟨k₀, rfl⟩ : ∃ k₀ : ℕ, p = -(k₀ : ℤ) - 1 := ⟨(-p - 1).toNat, by omega⟩
    have hterm : {j ∈ JIndex ΓZ I | eulerJTerm degΓ ω degx pos emb corr φ deg dualClass
        (fun _ => 1) n (τ n) j ≠ 0}.Finite := by
      choose B hB using hpsi
      refine eulerJTerm_finite_support degΓ ω degx pos emb corr φ deg dualClass (fun _ => 1) τ hτc
        hτ0 hωadd (fun n => ?_) n (fun q d => (B (q + 1) d).toNat) fun q d k i k₀ h => ?_
      · refine ((hω (n + 1)).biUnion fun γ _ => hemb (coord γ)).subset fun d hd => ?_
        exact Set.mem_iUnion₂.mpr ⟨emb d, hd, rfl⟩
      · refine eulerJTerm_eq_zero_of_corr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun x => hB _ _ _ _ ?_
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact (Int.self_le_toNat _).trans_lt h
    have hsplit : EV (eulerLoopCoeff ω degx pos H n (-(k₀ : ℤ) - 1) (f n)) =
        ∑ᶠ j ∈ JIndex ΓZ I, EV (eulerLoopCoeff ω degx pos H n (-(k₀ : ℤ) - 1)
          (eulerJTerm degΓ ω degx pos emb corr φ deg dualClass (fun _ => 1) n (τ n) j)) := by
      let L := EV.comp (eulerLoopCoeff ω degx pos H n (-(k₀ : ℤ) - 1)).toAddMonoidHom
      change L (f n) = ∑ᶠ j ∈ JIndex ΓZ I, L _
      have h1 : L ((HahnSeries.single 1 1 : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ]
          (1 : H)) = 0 := by
        change ψ ((Ξ ((φ.baseChange (EulerStage ω degx pos n)).repr (eulerLoopCoeff ω degx pos H n
          (-(k₀ : ℤ) - 1) ((HahnSeries.single 1 1 : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ]
            (1 : H))) i₀)).coeff a) = 0
        rw [hU, ite_eq_right (by omega), map_zero]
        exact map_zero ψ
      have h2 : L (τ n) = 0 := by
        change EV (eulerLoopCoeff ω degx pos H n (-(k₀ : ℤ) - 1) (τ n)) = 0
        rw [hτ, ite_eq_right (by omega), map_zero]
      rw [← hJ n, eulerJStage_def, map_add, map_add, h1, h2, zero_add, zero_add]
      exact AddMonoidHom.map_finsum_mem' L (hterm.subset fun j hj => hj)
    let R : ΓZ → I → ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) → ℂ := fun d i m =>
      (u d * superMonomial α m).coeff s *
          φ.repr (((-1 : LaurentPolynomial H) ^ ((m.toMultiset.countP
              fun b : I ×ₗ (ℕ ×ₗ ℤ) => decide (Odd (deg (ofLex b).1)) = true) * deg i) *
            (LaurentPolynomial.C (φdual i) * eul *
              AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
              (descendantBulkCoefficient
                (fun b : I ×ₗ (ℕ ×ₗ ℤ) => decide (Odd (deg (ofLex b).1))) m
                fun word => LaurentPolynomial.C
                    ((-1 : ℂ) ^ (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).1).sum) *
                  LaurentPolynomial.T
                    (word.map fun b : I ×ₗ (ℕ ×ₗ ℤ) => (ofLex (ofLex b).2).2).sum *
                  corr (word.length + 1) d
                    (Fin.snoc (fun j => φ (ofLex (word.get j)).1) (φ i))
                    (Fin.snoc (fun j => (ofLex (ofLex (word.get j)).2).1) k₀)))).coeff a) i₀
    have hbig : ∀ x : ΓZ × ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ),
        φ.repr ((u x.1 * superMonomial α x.2).coeff s • (twistedBigJCoefficient φ deg φdual eul corr
          x.1 x.2 (-(k₀ : ℤ) - 1)).coeff a) i₀ =
        if x.1 = 0 ∧ x.2.degree ≤ 1 then 0 else ∑ i, R x.1 i x.2 := by
      intro x
      have ht : (-(-(k₀ : ℤ) - 1) - 1).toNat = k₀ := by omega
      rw [twistedBigJCoefficient_of_neg _ _ _ _ _ _ _ _ (by omega), ht]
      by_cases hx : x.1 = 0 ∧ x.2.degree ≤ 1
      · rw [ite_eq_left hx, ite_eq_left hx]
        change φ.repr (_ • (0 : H)) i₀ = 0
        rw [smul_zero, map_zero, Finsupp.zero_apply]
      · rw [ite_eq_right hx, ite_eq_right hx, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
          map_smul, Finsupp.smul_apply, map_sum, Finsupp.finsetSum_apply, Finset.smul_sum]
        rfl
    have hsrc : (Function.support fun x : ΓZ × ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ) =>
        (u x.1 * superMonomial α x.2).coeff s • (twistedBigJCoefficient φ deg φdual eul corr
          x.1 x.2 (-(k₀ : ℤ) - 1)).coeff a).Finite := by
      have hαne : ∀ i k c s', (α (toLex (i, toLex (k, c)))).coeff s' ≠ 0 →
          (k = 1 ∧ c = 0) ∨ ∃ d ∈ (hfib s'.1).toFinset,
            ((e d s'.2).coeff (-c)).coeff (k : ℤ) ≠ 0 := by
        intro i k c s' h
        rw [hα] at h
        obtain ⟨-, h⟩ := ite_ne_right_iff.mp h
        obtain ⟨d, hd, hd'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        by_cases h1 : k = 1 ∧ c = 0
        · exact Or.inl h1
        · refine Or.inr ⟨d, hd, fun h2 => hd' ?_⟩
          rw [h2, ite_eq_right fun h => h1 h.2.2, sub_zero, map_zero, Finsupp.zero_apply]
      refine (finite_sources_of_substitution degx Eff hEff (fun d => coord (emb d)) hemb α hα0
        (fun i k s' => ?_) (fun i c s' => ?_) u hu corr hpsi φ deg φdual eul s a).subset
        fun x hx => ⟨fun h => hx ?_, -(k₀ : ℤ) - 1, fun h => hx ?_⟩
      · refine ((Set.finite_singleton (0 : ℤ)).union
          ((hfib s'.1).toFinset.finite_toSet.biUnion fun d _ => hefin d s'.2 k)).subset fun c hc => ?_
        rcases hαne i k c s' hc with h | ⟨d, hd, h⟩
        · exact Or.inl h.2
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨d, hd, h⟩)
      · refine ((Set.finite_singleton (1 : ℕ)).union
          ((hfib s'.1).toFinset.finite_toSet.biUnion fun d _ =>
            ((e d s'.2).coeff (-c)).coeff.support.finite_toSet.preimage
              (f := fun k : ℕ => (k : ℤ)) Nat.cast_injective.injOn)).subset fun k hk => ?_
        rcases hαne i k c s' hk with h | ⟨d, hd, h⟩
        · exact Or.inl h.1
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨d, hd, Finsupp.mem_support_iff.mpr h⟩)
      · dsimp only
        rw [h, zero_smul]
      · dsimp only
        rw [h, smul_zero]
    have hR : ∀ q d, ∃ M : ℕ, (∀ (k : Fin q → ℕ) i, (∃ j, M ≤ k j) →
        EV (eulerLoopCoeff ω degx pos H n (-(k₀ : ℤ) - 1) (eulerJTerm degΓ ω degx pos emb corr φ
          deg dualClass (fun _ => 1) n (τ n) ⟨q, d, k, i, k₀⟩)) = 0) ∧
        ∀ i, (Function.support fun m => if m.degree = q then R d i m else 0).Finite ∧
          ∑ k ∈ Fintype.piFinset (fun _ : Fin q => Finset.range M),
            EV (eulerLoopCoeff ω degx pos H n (-(k₀ : ℤ) - 1) (eulerJTerm degΓ ω degx pos emb corr
              φ deg dualClass (fun _ => 1) n (τ n) ⟨q, d, k, i, k₀⟩)) =
            ∑ᶠ m, if m.degree = q then R d i m else 0 := by
      intro q d
      obtain ⟨B, hB⟩ := hpsi (q + 1) d
      have hM : ∀ (x : Fin (q + 1) → H) (b : Fin (q + 1) → ℕ), (∃ j, B.toNat + 1 ≤ b j) →
          corr (q + 1) d x b = 0 := by
        rintro x b ⟨j, hj⟩
        refine hB x b ?_
        have h1 : (b j : ℤ) ≤ ∑ j, (b j : ℤ) :=
          Finset.single_le_sum (f := fun j => (b j : ℤ)) (fun _ _ => Int.natCast_nonneg _)
            (Finset.mem_univ j)
        have h2 := Int.self_le_toNat B
        omega
      refine ⟨B.toNat + 1, ?_, fun i => ?_⟩
      · rintro k i ⟨j, hj⟩
        rw [eulerJTerm_eq_zero_of_corr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun x =>
          hM x _ ⟨j.castSucc, by rw [Fin.snoc_castSucc]; exact hj⟩, map_zero, map_zero]
      · have h := sum_eulerJTerm_coeff_eq degΓ hdeg ω degx pos emb corr φ deg dualClass
          (fun i => LaurentPolynomial.C (φdual i) * eul) hdual n (τ n) Ξ ψ (fun d => π (u d))
          (fun b => π (α b)) (fun d => ?_) (fun c => ?_) hτα hpar hcomm q d i k₀ (B.toNat + 1) hM
          i₀ a
        · simp only [hπmon] at h
          exact h
        · rw [hmon, LaurentPolynomial.T_zero, mul_one]
          refine congrArg (fun x => LaurentPolynomial.C (π x)) (TwistSeries.ext (funext fun s' => ?_))
          rw [hu, familySeries_coeff]
          by_cases hs' : s' ∈ (familyTwist degx (effMonomialCone Eff) hEff).K ∧
              (familyTwist degx (effMonomialCone Eff) hEff).good s'
          · rw [ite_eq_left hs']
          · rw [ite_eq_right hs', ← hu d s', TwistSeries.coeff_eq_zero _ _ hs']
        · rw [laurentToEulerStage_def, AlgHom.comp_apply, laurentToEulerPoly_T]
          refine (hmon c 0).trans ?_
          rw [map_zero]
          change LaurentPolynomial.C (π (familySeries degx (effMonomialCone Eff) hEff
            fun s => if s = 0 then 1 else 0)) * _ = _
          rw [show (fun s : Lam × (J →₀ ℕ) => if s = 0 then (1 : ℂ) else 0) =
            fun s => if s = 0 then 1 else 0 from rfl]
          refine (congrArg (fun x => LaurentPolynomial.C (π x) * LaurentPolynomial.T c) ?_).trans
            (by rw [map_one, map_one, one_mul])
          convert familySeries_one degx (effMonomialCone Eff) hEff
    rw [hEV, hsplit, finsum_JIndex_eq_finsum_monomials (fun m => m.degree) _ R k₀
      (hterm.subset fun j hj => ⟨hj.1, fun h => hj.2 (by rw [h, map_zero, map_zero])⟩)
      (fun j hj => by
        by_contra h
        exact hj (by rw [eulerLoopCoeff_eulerJTerm_of_ne _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega),
          map_zero])) hR
      (hsrc.subset fun x hx h => hx (by
        have h' := hbig x
        dsimp only at h ⊢
        rw [← h', h, map_zero, Finsupp.zero_apply]))]
    let K : H →+ ℂ := AddMonoidHom.mk' (fun x => φ.repr x i₀)
      fun x y => by rw [map_add, Finsupp.add_apply]
    exact (finsum_congr fun x => (hbig x).symm).trans (AddMonoidHom.map_finsum K hsrc).symm

end HodgeAtoms
