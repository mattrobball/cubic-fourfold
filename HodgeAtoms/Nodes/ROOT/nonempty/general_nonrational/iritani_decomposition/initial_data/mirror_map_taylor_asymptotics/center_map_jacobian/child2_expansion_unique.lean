module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_center_inverse_lambda_uniqueness
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import HodgeAtoms.Blueprint.Attr

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- The expansion at inverse `λ = 0` determines its Laurent series: two Laurent series
that both expand the same localized class (each with its own clearing denominator) are
equal. Route: from `value den₁ * x = value p₁` and `value den₂ * x = value p₂`, the
polynomials `den₂ * p₁` and `den₁ * p₂` have the same value, hence are equal (evaluation at
`λ` is injective on polynomials over the Laurent polynomials in `z`: transport along the
trivial-action Künneth equivalence to `ℂ[λ, z]_loc ⊗ H*(F; ℂ)`, clear the finitely many
negative `z`-exponents, pull back along `ℂ[λ, z] → ℂ[λ, z]_loc` tensored with the identity,
and read off coefficients); both series then clear the common denominator `den₁ * den₂`
against that numerator by the cross-coefficient lemma (the second denominator's coefficients
are central), and same-clearing uniqueness
(`centerInverseLambda_series_unique_of_same_clearing`, generalised from commutative rings
to rings) gives equality. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique"]
theorem centerInverseLambdaExpansion_unique (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (x : LocalizedBorelLoopCohomology F ℂ)
      (s₁ s₂ : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      CenterInverseLambdaExpansion F x s₁ → CenterInverseLambdaExpansion F x s₂ → s₁ = s₂ := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro x s₁ s₂ h₁ h₂
  obtain ⟨t₁, p₁, hlead1, hunit1, hval1, hcoeff1⟩ :=
    (centerInverseLambdaExpansion_iff F x s₁).mp h₁
  obtain ⟨t₂, p₂, hlead2, hunit2, hval2, hcoeff2⟩ :=
    (centerInverseLambdaExpansion_iff F x s₂).mp h₂
  have hval1' : (t₁.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * x =
        p₁.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := hval1
  have hcoeff1' : ∀ n : ℤ, (t₁.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).sum
          (fun k d => d * s₁.coeff (n + k)) =
        if n ≤ 0 then p₁.coeff (-n).toNat else 0 := hcoeff1
  have hval2' : (t₂.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) * x =
        p₂.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := hval2
  have hcoeff2' : ∀ n : ℤ, (t₂.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).sum
          (fun k d => d * s₂.coeff (n + k)) =
        if n ≤ 0 then p₂.coeff (-n).toNat else 0 := hcoeff2
  have hval_mul : ∀ q₁ q₂ : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      (q₁ * q₂).eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
        q₁.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          q₂.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
    intro q₁ q₂
    have hf : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
        Commute (fixedDivisorBorelLaurentEvaluation F a) (localizedLambda F) := by
      intro a
      rw [localizedLambda_def]
      exact (Algebra.commutes (MvPolynomial.X true)
        (fixedDivisorBorelLaurentEvaluation F a)).symm
    rw [← Polynomial.eval₂RingHom'_apply _ _ hf (q₁ * q₂),
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₁,
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₂, map_mul]
  have hpoly_comm : ∀ (p q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      (∀ k, p.coeff k ∈ Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) →
      (∀ k, q.coeff k ∈ Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) →
      p * q = q * p := by
    intro p q hp hq
    apply Polynomial.ext
    intro m
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply Finset.sum_bij (fun ij _ => ij.swap)
    · intro ij hij
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij ⊢
      show ij.2 + ij.1 = m
      omega
    · intro a₁ _ a₂ _ h
      apply Prod.ext
      · exact congrArg Prod.snd h
      · exact congrArg Prod.fst h
    · intro b hb
      refine ⟨b.swap, ?_, Prod.swap_swap b⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hb ⊢
      show b.2 + b.1 = m
      omega
    · intro ij _
      exact Subalgebra.mem_center_iff.mp (hq ij.2) (p.coeff ij.1)
  have hcoeff_mul_monomial_eq_zero :
      ∀ (q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) (k : ℕ)
        (c : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) (m : ℕ), m < k →
        (q * Polynomial.monomial k c).coeff m = 0 := by
    intro q k c m hm
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have h2 : ij.2 < k := by
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      omega
    rw [Polynomial.coeff_monomial, Finsupp.single_apply,
      if_neg (show ¬ (k = ij.2) by omega), mul_zero]
  have hcoeff_monomial_mul_eq_zero :
      ∀ (q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) (k : ℕ)
        (c : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) (m : ℕ), m < k →
        (Polynomial.monomial k c * q).coeff m = 0 := by
    intro q k c m hm
    rw [Polynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have h1 : ij.1 < k := by
      have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      omega
    rw [Polynomial.coeff_monomial, Finsupp.single_apply,
      if_neg (show ¬ (k = ij.1) by omega), zero_mul]
  have hcent1 : ∀ k, (t₁.map (Subalgebra.center ℂ
      (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).coeff k ∈
      Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) := by
    intro k
    rw [Polynomial.coeff_map]
    exact (t₁.coeff k).2
  have hcent2 : ∀ k, (t₂.map (Subalgebra.center ℂ
      (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).coeff k ∈
      Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) := by
    intro k
    rw [Polynomial.coeff_map]
    exact (t₂.coeff k).2
  have hcross : ∀ (d₁ d₂ p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
      (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      (∀ k, d₂.coeff k ∈ Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) →
      (∀ m : ℤ, d₁.sum (fun k a => a * e.coeff (m + k)) =
        if m ≤ 0 then p.coeff (-m).toNat else 0) →
      ∀ n : ℤ, (d₁ * d₂).sum (fun m a => a * e.coeff (n + m)) =
        if n ≤ 0 then (d₂ * p).coeff (-n).toNat else 0 := by
    intro d₁ d₂ p e hd₂ hclear
    have hmono : ∀ (k : ℕ) (c : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        c ∈ Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) →
        ∀ n : ℤ, (d₁ * Polynomial.monomial k c).sum (fun m a => a * e.coeff (n + m)) =
          if n ≤ 0 then (Polynomial.monomial k c * p).coeff (-n).toNat else 0 := by
      intro k c hc n
      have hterm : ∀ i : ℕ,
          (d₁ * Polynomial.monomial k c).coeff (k + i) *
              e.coeff (n + ((k + i : ℕ) : ℤ)) =
            c * (d₁.coeff i * e.coeff ((n + (k : ℤ)) + (i : ℤ))) := by
        intro i
        have hci : (d₁ * Polynomial.monomial k c).coeff (k + i) = d₁.coeff i * c := by
          rw [add_comm k i]
          exact Polynomial.coeff_mul_monomial d₁ k i c
        have hidx : n + ((k + i : ℕ) : ℤ) = (n + (k : ℤ)) + (i : ℤ) := by
          push_cast
          ring
        rw [hci, hidx, ← mul_assoc,
          Subalgebra.mem_center_iff.mp hc (d₁.coeff i)]
      have hle : (d₁ * Polynomial.monomial k c).natDegree + 1 - k ≤
          d₁.natDegree + 1 := by
        have hle1 : (d₁ * Polynomial.monomial k c).natDegree ≤ d₁.natDegree + k := by
          calc (d₁ * Polynomial.monomial k c).natDegree ≤
                d₁.natDegree + (Polynomial.monomial k c).natDegree := by
                exact Polynomial.natDegree_mul_le
            _ ≤ d₁.natDegree + k := by
                have hmono_deg : (Polynomial.monomial k c).natDegree ≤ k :=
                  Polynomial.natDegree_monomial_le c
                omega
        omega
      have hIco : (∑ m ∈ Finset.Ico k ((d₁ * Polynomial.monomial k c).natDegree + 1),
            (d₁ * Polynomial.monomial k c).coeff m * e.coeff (n + (m : ℤ))) =
          ∑ m ∈ Finset.range ((d₁ * Polynomial.monomial k c).natDegree + 1),
            (d₁ * Polynomial.monomial k c).coeff m * e.coeff (n + (m : ℤ)) := by
        rw [Finset.range_eq_Ico]
        apply Finset.sum_subset (Finset.Ico_subset_Ico_left (Nat.zero_le k))
        intro m hm hmnot
        have hmk : m < k := by
          by_contra hge
          push_neg at hge
          exact hmnot (Finset.mem_Ico.mpr ⟨hge, (Finset.mem_Ico.mp hm).2⟩)
        rw [hcoeff_mul_monomial_eq_zero _ _ _ _ hmk, zero_mul]
      have hext : (∑ i ∈ Finset.range ((d₁ * Polynomial.monomial k c).natDegree + 1 - k),
            c * (d₁.coeff i * e.coeff ((n + (k : ℤ)) + (i : ℤ)))) =
          c * d₁.sum (fun i a => a * e.coeff ((n + (k : ℤ)) + i)) := by
        rw [Polynomial.sum_over_range _ (fun i => zero_mul _)]
        conv_rhs => rw [Finset.mul_sum]
        apply Finset.sum_subset (Finset.range_mono hle)
        intro i _ hi2
        have hge : (d₁ * Polynomial.monomial k c).natDegree + 1 - k ≤ i := by
          by_contra hlt
          have hlt2 : i < (d₁ * Polynomial.monomial k c).natDegree + 1 - k := by omega
          exact hi2 (Finset.mem_range.mpr hlt2)
        have hcoeff0 : d₁.coeff i * c = 0 := by
          have h0 : (d₁ * Polynomial.monomial k c).coeff (k + i) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [add_comm k i, Polynomial.coeff_mul_monomial] at h0
          exact h0
        calc c * (d₁.coeff i * e.coeff ((n + (k : ℤ)) + (i : ℤ)))
            = (d₁.coeff i * c) * e.coeff ((n + (k : ℤ)) + (i : ℤ)) := by
              rw [← mul_assoc, Subalgebra.mem_center_iff.mp hc (d₁.coeff i)]
          _ = 0 := by rw [hcoeff0, zero_mul]
      have hshift : (d₁ * Polynomial.monomial k c).sum (fun m a => a * e.coeff (n + m)) =
          c * (if n + (k : ℤ) ≤ 0 then p.coeff (-(n + (k : ℤ))).toNat else 0) := by
        rw [Polynomial.sum_over_range _ (fun m => zero_mul _), ← hIco,
          Finset.sum_Ico_eq_sum_range]
        simp only [hterm]
        rw [hext, hclear (n + (k : ℤ))]
      rw [hshift]
      by_cases hn : n ≤ 0
      · rw [if_pos hn]
        by_cases hk : k ≤ (-n).toNat
        · have hnk : n + (k : ℤ) ≤ 0 := by omega
          rw [if_pos hnk]
          have hj : (-n).toNat = ((-n).toNat - k) + k := (Nat.sub_add_cancel hk).symm
          rw [hj, Polynomial.coeff_monomial_mul]
          have hidx : (-n).toNat - k = (-(n + (k : ℤ))).toNat := by omega
          rw [hidx]
        · have hlt : (-n).toNat < k := by omega
          have hnk : ¬ n + (k : ℤ) ≤ 0 := by omega
          rw [if_neg hnk, mul_zero]
          exact (hcoeff_monomial_mul_eq_zero p k c _ hlt).symm
      · rw [if_neg hn]
        have hnk : ¬ n + (k : ℤ) ≤ 0 := by omega
        rw [if_neg hnk, mul_zero]
    have key : ∀ (s : Finset ℕ)
        (d₂ : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
        d₂.support ⊆ s →
        (∀ k, d₂.coeff k ∈ Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) →
        ∀ n : ℤ, (d₁ * d₂).sum (fun m a => a * e.coeff (n + m)) =
          if n ≤ 0 then (d₂ * p).coeff (-n).toNat else 0 := by
      intro s
      induction s using Finset.induction with
      | empty =>
          intro d₂ hd₂ _ n
          have h0 : d₂ = 0 := by
            apply Polynomial.ext
            intro k
            simp only [Polynomial.coeff_zero]
            by_contra hne
            exact absurd (hd₂ (Polynomial.mem_support_iff.mpr hne))
              (Finset.notMem_empty k)
          rw [h0]
          simp [Polynomial.sum_def]
      | insert k s hk ih =>
          intro d₂ hd₂ hcent n
          have hcleq : d₂.coeff k ∈ Subalgebra.center ℂ
              (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) := hcent k
          set d₂' := d₂ - Polynomial.monomial k (d₂.coeff k) with hd₂'def
          have hdecomp : d₂ = d₂' + Polynomial.monomial k (d₂.coeff k) := by
            rw [hd₂'def]
            exact (sub_add_cancel _ _).symm
          have hcoeff' : ∀ i, d₂'.coeff i = if i = k then 0 else d₂.coeff i := by
            intro i
            by_cases hik : i = k
            · subst hik
              simp [hd₂'def]
            · simp only [hd₂'def, Polynomial.coeff_sub, Polynomial.coeff_monomial,
                Finsupp.single_apply, if_neg hik,
                if_neg (show ¬ (k = i) from fun hkk => hik hkk.symm), sub_zero]
          have hsupp' : d₂'.support ⊆ s := by
            intro i hi
            rw [Polynomial.mem_support_iff, hcoeff'] at hi
            split_ifs at hi with hik
            · simp at hi
            · have hmem : i ∈ d₂.support := Polynomial.mem_support_iff.mpr hi
              have hmem2 := hd₂ hmem
              rw [Finset.mem_insert] at hmem2
              rcases hmem2 with h | h
              · exact absurd h hik
              · exact h
          have hcent' : ∀ i, d₂'.coeff i ∈ Subalgebra.center ℂ
              (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) := by
            intro i
            rw [hcoeff']
            split_ifs with hik
            · exact Subalgebra.zero_mem _
            · exact hcent i
          have ih_n := ih d₂' hsupp' hcent' n
          have hmono_n := hmono k (d₂.coeff k) hcleq n
          rw [hdecomp, mul_add,
            Polynomial.sum_add_index _ _ _ (fun i => zero_mul _)
              (fun i a b => add_mul a b _), ih_n, hmono_n, add_mul]
          by_cases hn : n ≤ 0 <;> simp [hn, Polynomial.coeff_add]
    exact key d₂.support d₂ (Finset.Subset.refl _) hd₂
  have hinj : ∀ q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      q.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) = 0 → q = 0 := by
    intro q hq
    have hswap : ∀ s : HomogeneousParameterLocalization ℂ,
        algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ) s =
          trivialActionLocalizedEquiv F (fun _ _ => rfl) (s ⊗ₜ[ℂ]
            (1 : OrdinaryCohomologyRing F ℂ)) := by
      intro s
      rw [(trivialActionLocalizedHom_spec F (fun _ _ => rfl)).2.1,
        (trivialActionLocalizedHom_spec F (fun _ _ => rfl)).1, map_one, map_one]
      rfl
    have hsymm_map : ∀ s : HomogeneousParameterLocalization ℂ,
        (trivialActionLocalizedEquiv F (fun _ _ => rfl)).symm
          (algebraMap (HomogeneousParameterLocalization ℂ)
            (LocalizedBorelLoopCohomology F ℂ) s) =
          s ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ) := by
      intro s
      rw [AlgEquiv.symm_apply_eq, hswap]
    have hlam : (trivialActionLocalizedEquiv F (fun _ _ => rfl)).symm (localizedLambda F) =
        algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
          (MvPolynomial.X true) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ) := by
      rw [localizedLambda_def,
        IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
          (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
          (MvPolynomial.X true), hsymm_map]
    let zu : (HomogeneousParameterLocalization ℂ)ˣ :=
      (IsLocalization.map_units (HomogeneousParameterLocalization ℂ)
        (⟨MvPolynomial.X false, Submonoid.subset_closure
          ⟨MvPolynomial.X_ne_zero false, 1, MvPolynomial.isHomogeneous_X ℂ false⟩⟩ :
          Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})).unit
    let ψ : LaurentPolynomial (OrdinaryCohomologyRing F ℂ) →+*
        (HomogeneousParameterLocalization ℂ ⊗[ℂ] OrdinaryCohomologyRing F ℂ) :=
      (trivialActionLocalizedEquiv F (fun _ _ => rfl)).symm.toRingEquiv.toRingHom.comp
        (fixedDivisorBorelLaurentEvaluation F)
    have hψeq : ∀ a, (trivialActionLocalizedEquiv F (fun _ _ => rfl)).symm
        (fixedDivisorBorelLaurentEvaluation F a) = ψ a := fun a => rfl
    have hψC : ∀ a, ψ (LaurentPolynomial.C a) =
        (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[ℂ] a := by
      intro a
      rw [← hψeq, (fixedDivisorBorelLaurentEvaluation_spec F).1,
        (embedOrdinaryToLocalized_spec).1 F a,
        ← (trivialActionLocalizedHom_spec F (fun _ _ => rfl)).2.1]
      simp
    have hψT : ∀ n : ℤ, ψ (LaurentPolynomial.T n) =
        ((zu ^ n : (HomogeneousParameterLocalization ℂ)ˣ) :
          HomogeneousParameterLocalization ℂ) ⊗ₜ[ℂ]
          (1 : OrdinaryCohomologyRing F ℂ) := by
      intro n
      rw [← hψeq, (fixedDivisorBorelLaurentEvaluation_spec F).2.1 n, hswap]
      simp
      rfl
    have hsumform : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
        a = ∑ n ∈ a.coeff.support, LaurentPolynomial.C (a.coeff n) *
          LaurentPolynomial.T n := by
      intro a
      refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
      simp only [AddMonoidAlgebra.coeff_sum, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single, Finsupp.finsetSum_apply, Finsupp.single_apply]
      by_cases hm : m ∈ a.coeff.support
      · rw [Finset.sum_eq_single m]
        · simp
        · intro b _ hb
          rw [if_neg hb]
        · intro hnot
          exact absurd hm hnot
      · rw [Finset.sum_eq_zero (s := a.coeff.support) (f := fun b =>
          if b = m then a.coeff b else 0) ?_]
        · exact Finsupp.notMem_support_iff.mp hm
        · intro b hb
          rw [if_neg]
          intro hbm
          exact hm (hbm ▸ hb)
    have hψexpand : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
        ψ a = ∑ j ∈ a.coeff.support, ((zu ^ j :
          (HomogeneousParameterLocalization ℂ)ˣ) :
          HomogeneousParameterLocalization ℂ) ⊗ₜ[ℂ] (a.coeff j) := by
      intro a
      conv_lhs => rw [hsumform a]
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, hψC, hψT, Algebra.TensorProduct.tmul_mul_tmul]
      simp
    have htransport : Polynomial.eval₂ ψ
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
          (MvPolynomial.X true) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) q = 0 := by
      have hsum : (trivialActionLocalizedEquiv F (fun _ _ => rfl)).symm
          (Polynomial.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) q) =
          Polynomial.eval₂ ψ
            (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
              (MvPolynomial.X true) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) q := by
        rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, map_sum]
        apply Finset.sum_congr rfl
        intro k _
        rw [map_mul, map_pow, hψeq, hlam]
      rw [← hsum, hq]
      simp
    have hpow : ∀ k : ℕ, ((algebraMap (MvPolynomial Bool ℂ)
          (HomogeneousParameterLocalization ℂ) (MvPolynomial.X true) ⊗ₜ[ℂ]
          (1 : OrdinaryCohomologyRing F ℂ)) ^ k) =
        ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
          (MvPolynomial.X true)) ^ k) ⊗ₜ[ℂ]
          (1 : OrdinaryCohomologyRing F ℂ) := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, Algebra.TensorProduct.one_def]
      | succ m ih =>
        rw [pow_succ, ih, Algebra.TensorProduct.tmul_mul_tmul, mul_one, ← pow_succ]
    have htotal : (∑ k ∈ Finset.range (q.natDegree + 1),
        ∑ j ∈ (q.coeff k).coeff.support,
          ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
              (MvPolynomial.X true)) ^ k *
            ((zu ^ j : (HomogeneousParameterLocalization ℂ)ˣ) :
              HomogeneousParameterLocalization ℂ)) ⊗ₜ[ℂ] ((q.coeff k).coeff j)) = 0 := by
      rw [Polynomial.eval₂_eq_sum_range] at htransport
      rw [← htransport]
      apply Finset.sum_congr rfl
      intro k _
      rw [hψexpand (q.coeff k), Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [hpow k, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        mul_comm (((zu ^ j : (HomogeneousParameterLocalization ℂ)ˣ) :
          HomogeneousParameterLocalization ℂ))
          ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
            (MvPolynomial.X true)) ^ k)]
    set M : ℕ := ∑ k ∈ Finset.range (q.natDegree + 1),
      ∑ j ∈ (q.coeff k).coeff.support, (-j).toNat with hMdef
    have hMbound : ∀ (k : ℕ) (j : ℤ), k ∈ Finset.range (q.natDegree + 1) →
        j ∈ (q.coeff k).coeff.support → 0 ≤ j + (M : ℤ) := by
      intro k j hk hj
      have hle1 : (-j).toNat ≤ ∑ j' ∈ (q.coeff k).coeff.support, (-j').toNat :=
        Finset.single_le_sum (f := fun j' => (-j').toNat) (fun i _ => Nat.zero_le _) hj
      have hle2 : (∑ j' ∈ (q.coeff k).coeff.support, (-j').toNat) ≤ M :=
        Finset.single_le_sum (f := fun k => ∑ j' ∈ (q.coeff k).coeff.support, (-j').toNat)
          (fun i _ => Finset.sum_nonneg (fun j' _ => Nat.zero_le _)) hk
      have hle : (-j).toNat ≤ M := le_trans hle1 hle2
      have hleZ : ((-j).toNat : ℤ) ≤ (M : ℤ) := by exact_mod_cast hle
      have hge : -j ≤ ((-j).toNat : ℤ) := by omega
      omega
    have htotal2 : (∑ k ∈ Finset.range (q.natDegree + 1),
        ∑ j ∈ (q.coeff k).coeff.support,
          ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
              (MvPolynomial.X true)) ^ k *
            ((zu ^ (j + (M : ℤ)) : (HomogeneousParameterLocalization ℂ)ˣ) :
              HomogeneousParameterLocalization ℂ)) ⊗ₜ[ℂ] ((q.coeff k).coeff j)) = 0 := by
      have hmul0 : (((zu ^ (M : ℤ) : (HomogeneousParameterLocalization ℂ)ˣ) :
            HomogeneousParameterLocalization ℂ) ⊗ₜ[ℂ]
            (1 : OrdinaryCohomologyRing F ℂ)) *
          (∑ k ∈ Finset.range (q.natDegree + 1),
            ∑ j ∈ (q.coeff k).coeff.support,
              ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
                  (MvPolynomial.X true)) ^ k *
                ((zu ^ j : (HomogeneousParameterLocalization ℂ)ˣ) :
                  HomogeneousParameterLocalization ℂ)) ⊗ₜ[ℂ]
                ((q.coeff k).coeff j)) = 0 := by
        rw [htotal, mul_zero]
      rw [← hmul0, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      congr 1
      calc (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
              (MvPolynomial.X true)) ^ k *
            ((zu ^ (j + (M : ℤ)) : (HomogeneousParameterLocalization ℂ)ˣ) :
              HomogeneousParameterLocalization ℂ)
          = (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
              (MvPolynomial.X true)) ^ k *
            (((zu ^ j : (HomogeneousParameterLocalization ℂ)ˣ) :
              HomogeneousParameterLocalization ℂ) *
            ((zu ^ (M : ℤ) : (HomogeneousParameterLocalization ℂ)ˣ) :
              HomogeneousParameterLocalization ℂ)) := by
            rw [zpow_add, Units.val_mul]
        _ = ((zu ^ (M : ℤ) : (HomogeneousParameterLocalization ℂ)ˣ) :
              HomogeneousParameterLocalization ℂ) *
            ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
              (MvPolynomial.X true)) ^ k *
            ((zu ^ j : (HomogeneousParameterLocalization ℂ)ˣ) :
              HomogeneousParameterLocalization ℂ)) := by ring
    have hSle : Submonoid.closure {p : MvPolynomial Bool ℂ |
        p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n} ≤
        nonZeroDivisors (MvPolynomial Bool ℂ) := by
      intro p hp
      induction hp using Submonoid.closure_induction with
      | mem p hp => exact mem_nonZeroDivisors_iff_ne_zero.mpr hp.1
      | one => exact one_mem _
      | mul p q _ _ hp hq => exact mul_mem hp hq
    set ι : MvPolynomial Bool ℂ →ₗ[ℂ] HomogeneousParameterLocalization ℂ :=
      (IsScalarTower.toAlgHom ℂ (MvPolynomial Bool ℂ)
        (HomogeneousParameterLocalization ℂ)).toLinearMap with hιdef
    have hιapply : ∀ x, ι x = algebraMap (MvPolynomial Bool ℂ)
        (HomogeneousParameterLocalization ℂ) x := fun x => by simp [hιdef]
    have hιinj : Function.Injective ι := by
      intro a b hab
      rw [hιapply, hιapply] at hab
      exact IsLocalization.injective _ hSle hab
    have htens : Function.Injective (TensorProduct.map ι
        (LinearMap.id : OrdinaryCohomologyRing F ℂ →ₗ[ℂ]
          OrdinaryCohomologyRing F ℂ)) := by
      obtain ⟨g, hg⟩ := ι.exists_leftInverse_of_injective
        (LinearMap.ker_eq_bot.mpr hιinj)
      apply Function.Injective.of_comp
        (f := TensorProduct.map g (LinearMap.id : OrdinaryCohomologyRing F ℂ →ₗ[ℂ]
          OrdinaryCohomologyRing F ℂ))
        (g := TensorProduct.map ι (LinearMap.id : OrdinaryCohomologyRing F ℂ →ₗ[ℂ]
          OrdinaryCohomologyRing F ℂ))
      intro x y hxy
      simp only [Function.comp_apply] at hxy
      have hgid : ∀ x, (TensorProduct.map g
          (LinearMap.id : OrdinaryCohomologyRing F ℂ →ₗ[ℂ]
            OrdinaryCohomologyRing F ℂ))
          ((TensorProduct.map ι
            (LinearMap.id : OrdinaryCohomologyRing F ℂ →ₗ[ℂ]
              OrdinaryCohomologyRing F ℂ)) x) = x := by
        intro x
        rw [TensorProduct.map_map]
        simp [hg]
      rw [hgid x, hgid y] at hxy
      exact hxy
    have hmv : (∑ k ∈ Finset.range (q.natDegree + 1),
        ∑ j ∈ (q.coeff k).coeff.support,
          ((MvPolynomial.X true : MvPolynomial Bool ℂ) ^ k *
            (MvPolynomial.X false : MvPolynomial Bool ℂ) ^
              (j + (M : ℤ)).toNat) ⊗ₜ[ℂ]
            ((q.coeff k).coeff j)) = 0 := by
      apply htens
      rw [map_zero, map_sum, ← htotal2]
      apply Finset.sum_congr rfl
      intro k hk
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [TensorProduct.map_tmul, LinearMap.id_apply, hιapply]
      congr 1
      have hcast : ((j + (M : ℤ)).toNat : ℤ) = j + (M : ℤ) :=
        Int.toNat_of_nonneg (hMbound k j hk hj)
      have hzu : ((zu ^ (j + (M : ℤ)) : (HomogeneousParameterLocalization ℂ)ˣ) :
            HomogeneousParameterLocalization ℂ) =
          (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
            (MvPolynomial.X false)) ^ (j + (M : ℤ)).toNat := by
        calc ((zu ^ (j + (M : ℤ)) : (HomogeneousParameterLocalization ℂ)ˣ) :
              HomogeneousParameterLocalization ℂ)
            = ((zu ^ ((j + (M : ℤ)).toNat : ℤ) :
                (HomogeneousParameterLocalization ℂ)ˣ) :
              HomogeneousParameterLocalization ℂ) := by rw [hcast]
          _ = ((zu : HomogeneousParameterLocalization ℂ)) ^
              (j + (M : ℤ)).toNat := by
              rw [zpow_natCast, Units.val_pow_eq_pow_val]
          _ = (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
              (MvPolynomial.X false)) ^ (j + (M : ℤ)).toNat := by
              congr 1
      rw [hzu]
      simp [map_mul, map_pow]
    have hexp_true : ∀ {k k' : ℕ} {m m' : ℕ},
        Finsupp.single true k + Finsupp.single false m =
          Finsupp.single true k' + Finsupp.single false m' → k = k' := by
      intro k k' m m' heq
      have h2 := congrArg (fun f : Bool →₀ ℕ => f true) heq
      simp only [Finsupp.add_apply, Finsupp.single_apply] at h2
      simp at h2
      exact h2
    have hexp_false : ∀ {k k' : ℕ} {m m' : ℕ},
        Finsupp.single true k + Finsupp.single false m =
          Finsupp.single true k' + Finsupp.single false m' → m = m' := by
      intro k k' m m' heq
      have h2 := congrArg (fun f : Bool →₀ ℕ => f false) heq
      simp only [Finsupp.add_apply, Finsupp.single_apply] at h2
      simp at h2
      exact h2
    have hextract : ∀ (k₀ : ℕ) (j₀ : ℤ), (q.coeff k₀).coeff j₀ = 0 := by
      intro k₀ j₀
      by_cases hk₀ : k₀ ∈ Finset.range (q.natDegree + 1)
      · by_cases hj₀ : j₀ ∈ (q.coeff k₀).coeff.support
        · exfalso
          have hcoeffne : (q.coeff k₀).coeff j₀ ≠ 0 :=
            Finsupp.mem_support_iff.mp hj₀
          apply hcoeffne
          set e : Bool →₀ ℕ := Finsupp.single true k₀ +
            Finsupp.single false (j₀ + (M : ℤ)).toNat with hedef
          have hcoeffterm : ∀ (k : ℕ) (j : ℤ),
              MvPolynomial.lcoeff ℂ e ((MvPolynomial.X true) ^ k *
                (MvPolynomial.X false) ^ (j + (M : ℤ)).toNat) =
              if Finsupp.single true k +
                  Finsupp.single false (j + (M : ℤ)).toNat = e
                then (1 : ℂ) else 0 := by
            intro k j
            rw [MvPolynomial.lcoeff_apply, MvPolynomial.X_pow_eq_monomial,
              MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial]
            simp
          have hL := congrArg (fun y => (TensorProduct.lid ℂ
              (OrdinaryCohomologyRing F ℂ))
              ((TensorProduct.map (MvPolynomial.lcoeff ℂ e)
                (LinearMap.id : OrdinaryCohomologyRing F ℂ →ₗ[ℂ]
                  OrdinaryCohomologyRing F ℂ)) y)) hmv
          simp only [map_sum, map_zero, TensorProduct.map_tmul, LinearMap.id_apply,
            TensorProduct.lid_tmul, hcoeffterm] at hL
          have hsumk : ∀ k ∈ Finset.range (q.natDegree + 1),
              (∑ j ∈ (q.coeff k).coeff.support,
                (if Finsupp.single true k +
                    Finsupp.single false (j + (M : ℤ)).toNat = e
                  then (1 : ℂ) else 0) • ((q.coeff k).coeff j)) =
              if k = k₀ then (q.coeff k₀).coeff j₀ else 0 := by
            intro k hk
            by_cases hkk : k = k₀
            · subst hkk
              rw [Finset.sum_eq_single_of_mem j₀ hj₀]
              · rw [if_pos rfl, one_smul, if_pos rfl]
              · intro j hj hjne
                rw [if_neg, zero_smul]
                intro heq
                rw [hedef] at heq
                have hm : (j + (M : ℤ)).toNat = (j₀ + (M : ℤ)).toNat :=
                  hexp_false heq
                have hb1 := hMbound k j hk hj
                have hb2 := hMbound k j₀ hk hj₀
                apply hjne
                omega
            · rw [if_neg hkk]
              apply Finset.sum_eq_zero
              intro j hj
              rw [if_neg, zero_smul]
              intro heq
              rw [hedef] at heq
              exact hkk (hexp_true heq)
          rw [Finset.sum_congr rfl hsumk] at hL
          rw [Finset.sum_eq_single_of_mem k₀ hk₀] at hL
          · rw [if_pos rfl] at hL
            exact hL
          · intro k _ hkne
            rw [if_neg hkne]
        · exact Finsupp.notMem_support_iff.mp hj₀
      · have hlt : q.natDegree < k₀ := by
          by_contra hge
          push_neg at hge
          exact hk₀ (Finset.mem_range.mpr (Nat.lt_succ_of_le hge))
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    refine AddMonoidAlgebra.ext (Finsupp.ext fun j => ?_)
    exact hextract k j
  have hnum : (t₂.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) * p₁ =
      (t₁.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) * p₂ := by
    have hf : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
        Commute (fixedDivisorBorelLaurentEvaluation F a) (localizedLambda F) := by
      intro a
      rw [localizedLambda_def]
      exact (Algebra.commutes (MvPolynomial.X true)
        (fixedDivisorBorelLaurentEvaluation F a)).symm
    have hcomm : (t₁.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
            (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          (t₂.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
            (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
        (t₂.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
            (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          (t₁.map (Subalgebra.center ℂ
            (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
            (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
      rw [← hval_mul, ← hval_mul, hpoly_comm _ _ hcent1 hcent2]
    have hvaleq : ((t₂.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) * p₁).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
        ((t₁.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) * p₂).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
      rw [hval_mul, hval_mul, ← hval1', ← hval2', ← mul_assoc, ← mul_assoc, hcomm]
    apply sub_eq_zero.mp
    apply hinj
    rw [← Polynomial.eval₂RingHom'_apply _ _ hf, map_sub,
      Polynomial.eval₂RingHom'_apply, Polynomial.eval₂RingHom'_apply, hvaleq, sub_self]
  have hleadA : IsUnit (((t₁.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) *
      (t₂.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).leadingCoeff) := by
    by_cases hsub : Subsingleton (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))
    · haveI := hsub
      convert isUnit_one
    · haveI : Nontrivial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
        not_subsingleton_iff_nontrivial.mp hsub
      have hvalinj : Function.Injective ⇑(Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom :=
        fun a b hab => Subtype.ext (show (a : LaurentPolynomial
          (OrdinaryCohomologyRing F ℂ)) = (b : LaurentPolynomial
          (OrdinaryCohomologyRing F ℂ)) from hab)
      have hleadA1 : IsUnit ((t₁.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).leadingCoeff) := by
        rw [Polynomial.leadingCoeff_map_of_injective hvalinj]
        exact IsUnit.map _ hlead1
      have hleadA2 : IsUnit ((t₂.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).leadingCoeff) := by
        rw [Polynomial.leadingCoeff_map_of_injective hvalinj]
        exact IsUnit.map _ hlead2
      rw [Polynomial.leadingCoeff_mul' (IsUnit.ne_zero (IsUnit.mul hleadA1 hleadA2))]
      exact IsUnit.mul hleadA1 hleadA2
  have hc1 : ∀ n : ℤ, ((t₁.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) *
      (t₂.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).sum
        (fun k d => d * s₁.coeff (n + k)) =
      if n ≤ 0 then ((t₂.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) *
          p₁).coeff (-n).toNat else 0 := by
    exact hcross _ _ _ _ hcent2 hcoeff1'
  have hc2 : ∀ n : ℤ, ((t₂.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) *
      (t₁.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).sum
        (fun k d => d * s₂.coeff (n + k)) =
      if n ≤ 0 then ((t₁.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) *
          p₂).coeff (-n).toNat else 0 := by
    exact hcross _ _ _ _ hcent1 hcoeff2'
  have hdencomm : (t₂.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) *
      (t₁.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) =
      (t₁.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) *
      (t₂.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) := by
    exact (hpoly_comm _ _ hcent1 hcent2).symm
  rw [hdencomm, ← hnum] at hc2
  exact centerInverseLambda_series_unique_of_same_clearing _ _ _ _ hleadA hc1 hc2

end HodgeAtoms
