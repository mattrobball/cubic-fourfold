module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.translate_series
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.translation
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.general_comp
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

/-- Translation `λ ↦ λ - z` on expansions at `1 / λ = 0`: if `x` has the
expansion `e`, then its translate by one step in `λ` has the translated
expansion `e'` obtained by substituting `λ - z` for `λ`. -/
@[blueprint "center_inverse_lambda_expansion.translate"]
theorem centerInverseLambdaExpansion_translate (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (x : LocalizedBorelLoopCohomology F ℂ)
      (e e' : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      (∀ m : ℤ, e'.coeff m =
        ∑ᶠ i : ℕ, (Ring.choose (m - 1) i) •
          ((LaurentPolynomial.T 1) ^ i * e.coeff (m - (i : ℤ)))) →
      CenterInverseLambdaExpansion F x e →
      CenterInverseLambdaExpansion F (localizedBorelTranslate F (fun _ _ => rfl) 1 x) e' := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro x e e' he' hx
  obtain ⟨s, p, hlead, hunit, hval, hcoeff⟩ := (centerInverseLambdaExpansion_iff F x e).mp hx
  have hzT : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
      LaurentPolynomial.T 1 * a = a * LaurentPolynomial.T 1 :=
    fun a => (LaurentPolynomial.commute_T 1 a).eq
  set zc : Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :=
    ⟨LaurentPolynomial.T 1, by
      rw [Subalgebra.mem_center_iff]
      intro b
      exact (LaurentPolynomial.commute_T 1 b).eq.symm⟩ with hzcdef
  have hevz : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T 1) =
      localizedZ F := by
    have h := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
    rw [localizedZ_def]
    simpa using h
  have hτ1 : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
      localizedBorelTranslate F (fun _ _ => rfl) 1
          (fixedDivisorBorelLaurentEvaluation F a) =
        fixedDivisorBorelLaurentEvaluation F a :=
    (localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation F 1).1
  have htauL : localizedBorelTranslate F (fun _ _ => rfl) 1 (localizedLambda F) =
      localizedLambda F -
        fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T 1) := by
    rw [hevz]
    have h2 := (localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation F 1).2
    simpa using h2
  have hf2 : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
      Commute (fixedDivisorBorelLaurentEvaluation F a) (localizedLambda F) := by
    intro a
    rw [localizedLambda_def]
    exact (Algebra.commutes (MvPolynomial.X true)
      (fixedDivisorBorelLaurentEvaluation F a)).symm
  have hevalr : Polynomial.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)
        (Polynomial.X - Polynomial.C (LaurentPolynomial.T 1)) =
      localizedLambda F -
        fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T 1) := by
    rw [← Polynomial.eval₂RingHom'_apply _ _ hf2, map_sub,
      Polynomial.eval₂RingHom'_apply, Polynomial.eval₂RingHom'_apply,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
  have hcomp : ∀ q : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      Polynomial.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)
          (q.comp (Polynomial.X - Polynomial.C (LaurentPolynomial.T 1))) =
        localizedBorelTranslate F (fun _ _ => rfl) 1
          (q.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) := by
    intro q
    induction q using Polynomial.induction_on with
    | C a =>
      simp only [Polynomial.C_comp, Polynomial.eval₂_C, hτ1]
    | add p₁ p₂ hp1 hp2 =>
      simp only [Polynomial.add_comp, Polynomial.eval₂_add, map_add]
      rw [hp1, hp2]
    | monomial n a ih =>
      have hCX : (Polynomial.C a * Polynomial.X ^ (n + 1)) =
          (Polynomial.C a * Polynomial.X ^ n) * Polynomial.X := by
        rw [pow_succ, mul_assoc]
      rw [hCX, comp_mul_X_sub_C hzT, Polynomial.X_comp]
      have e1 : Polynomial.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)
            (((Polynomial.C a * Polynomial.X ^ n).comp
              (Polynomial.X - Polynomial.C (LaurentPolynomial.T 1))) *
              (Polynomial.X - Polynomial.C (LaurentPolynomial.T 1))) =
          Polynomial.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)
              ((Polynomial.C a * Polynomial.X ^ n).comp
                (Polynomial.X - Polynomial.C (LaurentPolynomial.T 1))) *
            Polynomial.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)
              (Polynomial.X - Polynomial.C (LaurentPolynomial.T 1)) := by
        rw [← Polynomial.eval₂RingHom'_apply _ _ hf2, map_mul,
          Polynomial.eval₂RingHom'_apply, Polynomial.eval₂RingHom'_apply]
      have e2 : Polynomial.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)
            ((Polynomial.C a * Polynomial.X ^ n) * Polynomial.X) =
          Polynomial.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)
              (Polynomial.C a * Polynomial.X ^ n) *
            localizedLambda F := by
        rw [← Polynomial.eval₂RingHom'_apply _ _ hf2, map_mul,
          Polynomial.eval₂RingHom'_apply, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_X]
      rw [e1, e2, map_mul, ih, hevalr, htauL]

  have hlead' : IsUnit (s.comp (Polynomial.X - Polynomial.C zc)).leadingCoeff :=
    isUnit_leadingCoeff_comp_X_sub_C s zc hlead
  refine (centerInverseLambdaExpansion_iff F _ e').mpr
    ⟨s.comp (Polynomial.X - Polynomial.C zc),
      p.comp (Polynomial.X - Polynomial.C (LaurentPolynomial.T 1)),
      hlead', ?_, ?_, ?_⟩
  · show IsUnit (((s.comp (Polynomial.X - Polynomial.C zc)).map
        ((Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).eval₂
        (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F))
    rw [Polynomial.map_comp]
    refine Eq.mp ?_ (hunit.map (localizedBorelTranslate F (fun _ _ => rfl) 1))
    congr 1
    rw [← hcomp]
    congr 2
    apply Polynomial.ext
    intro k
    simp only [Polynomial.coeff_map, Polynomial.coeff_sub, hzcdef]
    rw [map_sub]
    by_cases hk0 : k = 0
    · subst hk0; simp [hzcdef]
    · by_cases hk1 : k = 1
      · subst hk1; simp [hzcdef]
      · simp [Polynomial.coeff_X, Polynomial.coeff_C, hk0, hk1]
  · show (((s.comp (Polynomial.X - Polynomial.C zc)).map
          ((Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) *
        (localizedBorelTranslate F (fun _ _ => rfl) 1 x) =
      (p.comp (Polynomial.X - Polynomial.C (LaurentPolynomial.T 1))).eval₂
        (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)
    rw [Polynomial.map_comp]
    refine Eq.trans (b := (localizedBorelTranslate F (fun _ _ => rfl) 1)
        (Polynomial.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)
          (Polynomial.map
            ((Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)
            s)) *
      localizedBorelTranslate F (fun _ _ => rfl) 1 x) ?_ ?_
    · congr 1
      rw [← hcomp]
      congr 2
      apply Polynomial.ext
      intro k
      simp only [Polynomial.coeff_map, Polynomial.coeff_sub, hzcdef]
      rw [map_sub]
      by_cases hk0 : k = 0
      · subst hk0; simp [hzcdef]
      · by_cases hk1 : k = 1
        · subst hk1; simp [hzcdef]
        · simp [Polynomial.coeff_X, Polynomial.coeff_C, hk0, hk1]
    · rw [← map_mul, hval, ← hcomp]
  · intro n
    show ((s.comp (Polynomial.X - Polynomial.C zc)).map
          ((Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).sum
          (fun k a => a * e'.coeff (n + (k : ℤ))) =
        if n ≤ 0 then
          (p.comp (Polynomial.X - Polynomial.C (LaurentPolynomial.T 1))).coeff (-n).toNat
        else 0
    rw [Polynomial.map_comp]
    convert sum_comp_X_sub_C_translate (LaurentPolynomial.T 1) hzT e e' he'
      (Polynomial.map
        ((Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom) s) n using 2
    · congr 1
      apply Polynomial.ext
      intro k
      simp only [Polynomial.coeff_map, Polynomial.coeff_sub, hzcdef]
      rw [map_sub]
      by_cases hk0 : k = 0
      · subst hk0; simp [hzcdef]
      · by_cases hk1 : k = 1
        · subst hk1; simp [hzcdef]
        · simp [Polynomial.coeff_X, Polynomial.coeff_C, hk0, hk1]
    · have hper : ∀ i : ℕ, (Ring.choose (n - 1) i) • ((LaurentPolynomial.T 1) ^ i *
          ((s.map ((Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom)).sum
            (fun k a => a * e.coeff (n - (i : ℤ) + (k : ℤ))))) =
        (Ring.choose (n - 1) i) • ((LaurentPolynomial.T 1) ^ i *
          (if n - (i : ℤ) ≤ 0 then p.coeff (-(n - (i : ℤ))).toNat else 0)) := by
        intro i
        rw [hcoeff (n - (i : ℤ))]
      rw [finsum_congr hper]
      exact (finsum_translate_coeff_comp_X_sub_C (LaurentPolynomial.T 1) hzT p n).symm

end HodgeAtoms
