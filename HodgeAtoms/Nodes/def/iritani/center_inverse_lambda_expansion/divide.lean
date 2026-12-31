module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.translate_series
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.translate_claims
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_linear
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

public section

open CategoryTheory

namespace HodgeAtoms

/-- Coefficients of the solution series obtained by dividing by a central
polynomial: defined downward from the top coefficient, starting from zero
below `m0`. -/
private def divideCoeff {A : Type*} [Ring A] (â : ℕ → A) (d : ℕ) (w : Aˣ)
    (e : LaurentSeries A) (m0 : ℤ) (j : ℕ) : A :=
  ((w⁻¹ : Aˣ) : A) * (e.coeff (m0 + (j : ℤ) - (d : ℤ)) -
    ∑ k ∈ Finset.range d, â k *
      (if (j : ℤ) - (d : ℤ) + (k : ℤ) < 0 then 0
        else if k < d then divideCoeff â d w e m0 ((j : ℤ) - (d : ℤ) + (k : ℤ)).toNat else 0))
termination_by j
decreasing_by
  rename_i hcond
  omega

/-- The defining equation for `divideCoeff`. -/
private theorem divideCoeff_apply {A : Type*} [Ring A] (â : ℕ → A) (d : ℕ) (w : Aˣ)
    (e : LaurentSeries A) (m0 : ℤ) (j : ℕ) :
    divideCoeff â d w e m0 j = ((w⁻¹ : Aˣ) : A) * (e.coeff (m0 + (j : ℤ) - (d : ℤ)) -
      ∑ k ∈ Finset.range d, â k *
        (if (j : ℤ) - (d : ℤ) + (k : ℤ) < 0 then 0
          else if k < d then divideCoeff â d w e m0 ((j : ℤ) - (d : ℤ) + (k : ℤ)).toNat
            else 0)) := by
  rw [divideCoeff]

/-- Dividing a Laurent series by a central polynomial with unit leading
coefficient: a solution series exists, obtained by solving coefficient by
coefficient from the top coefficient down. -/
theorem laurentSeries_exists_divide {A : Type*} [Ring A] [Algebra ℂ A]
    (P : Polynomial (Subalgebra.center ℂ A)) (hP : IsUnit P.leadingCoeff)
    (e : LaurentSeries A) :
    ∃ g : LaurentSeries A, ∀ n : ℤ,
      (P.map (Subalgebra.center ℂ A).val.toRingHom).sum
          (fun k a => a * g.coeff (n + (k : ℤ))) = e.coeff n := by
  rcases subsingleton_or_nontrivial A with hsub | hnontriv
  · refine ⟨0, fun n => ?_⟩
    have he0 : e.coeff n = 0 := Subsingleton.elim _ _
    rw [he0, Polynomial.sum_over_range' _ (fun k => by simp) _
      (show (P.map (Subalgebra.center ℂ A).val.toRingHom).natDegree <
        (P.map (Subalgebra.center ℂ A).val.toRingHom).natDegree + 1 by omega)]
    apply Finset.sum_eq_zero
    intro k _
    simp
  · haveI := hnontriv
    haveI : Nontrivial (Subalgebra.center ℂ A) := inferInstance
    obtain ⟨N, hN⟩ := exists_coeff_eq_zero_of_lt e
    set d := P.natDegree with hd
    have hlead_ne : P.leadingCoeff ≠ 0 := hP.ne_zero
    have hvalinj : Function.Injective ((Subalgebra.center ℂ A).val.toRingHom) :=
      fun a b hab => Subtype.ext hab
    have hd_eq : (P.map (Subalgebra.center ℂ A).val.toRingHom).natDegree = d := by
      apply le_antisymm
      · have hle := Polynomial.natDegree_map_le
          (f := (Subalgebra.center ℂ A).val.toRingHom) (p := P)
        omega
      · apply Polynomial.le_natDegree_of_ne_zero
        have hne : ((Subalgebra.center ℂ A).val.toRingHom) P.leadingCoeff ≠ 0 := by
          intro h0
          apply hlead_ne
          have h0' : ((Subalgebra.center ℂ A).val.toRingHom) P.leadingCoeff =
              ((Subalgebra.center ℂ A).val.toRingHom) (0 : Subalgebra.center ℂ A) := by
            rw [h0]
            simp
          exact hvalinj h0'
        rwa [Polynomial.coeff_map, hd, Polynomial.coeff_natDegree]
    set w : Aˣ := (hP.map (Subalgebra.center ℂ A).val.toRingHom).unit with hwdef
    have hw : (w : A) = (P.map (Subalgebra.center ℂ A).val.toRingHom).coeff d := by
      rw [hwdef, IsUnit.unit_spec, Polynomial.coeff_map, hd, Polynomial.coeff_natDegree]
    set m0 : ℤ := N - (d : ℤ) with hm0
    set G := divideCoeff (fun k => (P.map (Subalgebra.center ℂ A).val.toRingHom).coeff k)
      d w e m0 with hGdef
    set gfun : ℤ → A := fun m => if m < m0 then 0 else G (m - m0).toNat with hgfun
    have hgPWO : (Function.support gfun).IsPWO := by
      have hIci : (Set.Ici m0).IsPWO := by
        intro f
        by_contra hcon
        have hf0 : m0 ≤ (f 0).1 := (f 0).2
        have hdec : ∀ n : ℕ, (f n).1 + (n : ℤ) ≤ (f 0).1 := by
          intro n
          induction n with
          | zero => simp
          | succ k ih =>
            have h1 : ¬ (f k).1 ≤ (f (k + 1)).1 := by
              intro hle
              exact hcon ⟨k, k + 1, Nat.lt_succ_self k, hle⟩
            have h2 : (f (k + 1)).1 < (f k).1 := not_le.mp h1
            have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
            omega
        have hn := hdec ((f 0).1 - m0 + 1).toNat
        have hfmem : m0 ≤ (f ((f 0).1 - m0 + 1).toNat).1 := (f _).2
        have hcast2 : ((((f 0).1 - m0 + 1).toNat : ℕ) : ℤ) = (f 0).1 - m0 + 1 := by omega
        omega
      refine hIci.mono ?_
      intro m hm
      simp only [Function.mem_support, ne_eq] at hm
      simp only [Set.mem_Ici]
      by_contra hlt
      replace hlt : m < m0 := not_le.mp hlt
      apply hm
      simp [hgfun, if_pos hlt]
    refine ⟨HahnSeries.mk gfun hgPWO, fun n => ?_⟩
    show (P.map (Subalgebra.center ℂ A).val.toRingHom).sum
        (fun k a => a * gfun (n + (k : ℤ))) = e.coeff n
    have hkey : ∀ m : ℤ, m0 ≤ m →
        (P.map (Subalgebra.center ℂ A).val.toRingHom).coeff d * gfun m =
          e.coeff (m - (d : ℤ)) -
            ∑ k ∈ Finset.range d, (P.map (Subalgebra.center ℂ A).val.toRingHom).coeff k *
              gfun (m - (d : ℤ) + (k : ℤ)) := by
      intro m hm
      have hj : (((m - m0).toNat : ℕ) : ℤ) = m - m0 :=
        Int.toNat_of_nonneg (by omega)
      have hgf : gfun m = G (m - m0).toNat := by
        simp only [hgfun, if_neg (show ¬ m < m0 by omega)]
      have hinv : (w : A) * ((w⁻¹ : Aˣ) : A) = 1 := Units.mul_inv w
      rw [hgf, hGdef, divideCoeff_apply, ← hw, ← mul_assoc, hinv, one_mul, hj]
      have hmdeq : m0 + (m - m0) - (d : ℤ) = m - (d : ℤ) := by ring
      rw [hmdeq]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.mem_range] at hk
      by_cases hc : m - (d : ℤ) + (k : ℤ) < m0
      · have h1 : m - m0 - (d : ℤ) + (k : ℤ) < 0 := by omega
        rw [if_pos h1]
        simp [hgfun, if_pos hc]
      · rw [if_neg (show ¬ (m - m0 - (d : ℤ) + (k : ℤ) < 0) by omega), if_pos hk]
        simp only [hgfun, if_neg hc]
        congr 1
        exact congrArg G (congrArg Int.toNat (by ring))
    by_cases hcase : n + (d : ℤ) < m0
    · rw [Polynomial.sum_over_range' (f := fun k a => a * gfun (n + (k : ℤ))) _
          (fun k => by simp) (d + 1) (by omega),
        show e.coeff n = 0 from hN n (by omega)]
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_range] at hk
      have h0 : gfun (n + (k : ℤ)) = 0 := by
        simp [hgfun, if_pos (show n + (k : ℤ) < m0 by omega)]
      simp [h0]
    · have hm : m0 ≤ n + (d : ℤ) := by omega
      have hk := hkey (n + (d : ℤ)) hm
      rw [show n + (d : ℤ) - (d : ℤ) = n by ring] at hk
      rw [Polynomial.sum_over_range' (f := fun k a => a * gfun (n + (k : ℤ))) _
          (fun k => by simp) (d + 1) (by omega), Finset.sum_range_succ, hk]
      abel

/-- Dividing an expansion at `1 / λ = 0` by a central polynomial with unit
leading coefficient and unit value: the quotient class has the quotient
series as its expansion, with denominator multiplied by the polynomial. -/
@[blueprint "center_inverse_lambda_expansion.divide"]
theorem centerInverseLambdaExpansion_divide (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (P : Polynomial (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))))
      (x y : LocalizedBorelLoopCohomology F ℂ)
      (e g : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      IsUnit P.leadingCoeff →
      IsUnit ((P.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) →
      ((P.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) * y = x →
      CenterInverseLambdaExpansion F x e →
      (∀ n : ℤ, (P.map (Subalgebra.center ℂ
          (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).sum
          (fun k a => a * g.coeff (n + (k : ℤ))) = e.coeff n) →
      CenterInverseLambdaExpansion F y g := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro P x y e g hPlead hPval hxy hx hg
  obtain ⟨s, p, hlead, hunit, hval, hcoeff⟩ := (centerInverseLambdaExpansion_iff F x e).mp hx
  have hf : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
      Commute (fixedDivisorBorelLaurentEvaluation F a) (localizedLambda F) := by
    intro a
    rw [localizedLambda_def]
    exact (Algebra.commutes (MvPolynomial.X true)
      (fixedDivisorBorelLaurentEvaluation F a)).symm
  have hmul : ∀ q₁ q₂ : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      (q₁ * q₂).eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
        q₁.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          q₂.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
    intro q₁ q₂
    rw [← Polynomial.eval₂RingHom'_apply _ _ hf (q₁ * q₂),
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₁,
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₂, map_mul]
  have hlead' : IsUnit (s * P).leadingCoeff := by
    rcases subsingleton_or_nontrivial
      (Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) with hsub | hnontriv
    · exact isUnit_of_subsingleton _
    · haveI := hnontriv
      rw [Polynomial.leadingCoeff_mul' (hlead.mul hPlead).ne_zero]
      exact hlead.mul hPlead
  refine (centerInverseLambdaExpansion_iff F _ g).mpr ⟨s * P, p, hlead', ?_, ?_, ?_⟩
  · show IsUnit (((s * P).map
        ((Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).eval₂
        (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F))
    rw [Polynomial.map_mul, hmul]
    exact hunit.mul hPval
  · show (((s * P).map
          ((Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) * y =
      p.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)
    rw [Polynomial.map_mul, hmul, mul_assoc, hxy, hval]
  · intro n
    show ((s * P).map
          ((Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).sum
          (fun k a => a * g.coeff (n + (k : ℤ))) =
        if n ≤ 0 then p.coeff (-n).toNat else 0
    rw [Polynomial.map_mul, sum_mul_assoc_coeff]
    have h2 : (s.map ((Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).sum
          (fun j a => a * ((P.map ((Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).sum
            (fun k b => b * g.coeff (n + (j : ℤ) + (k : ℤ))))) =
        (s.map ((Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).sum
          (fun j a => a * e.coeff (n + (j : ℤ))) := by
      rw [Polynomial.sum_over_range' (f := fun j a => a * ((P.map ((Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).sum
            (fun k b => b * g.coeff (n + (j : ℤ) + (k : ℤ))))) _
        (fun k => by simp) _ (Nat.lt_succ_self _),
      Polynomial.sum_over_range' (f := fun j a => a * e.coeff (n + (j : ℤ))) _
        (fun k => by simp) _ (Nat.lt_succ_self _)]
      apply Finset.sum_congr rfl
      intro j _
      rw [hg (n + (j : ℤ))]
    rw [h2]
    exact hcoeff n


end HodgeAtoms
