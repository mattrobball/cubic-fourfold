module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_lambda_translate
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_lambda_translate_neg
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api

public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false

variable (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
  (htriv : ∀ (t : ℂˣ) (x : F), t • x = x)

/-- The denominator-one image of the loop class `z` is `localizedZ`. -/
theorem borelLoopToRational_X :
    borelLoopToRational F Polynomial.X = localizedZ F := by
  rw [localizedZ_def]
  have hX : (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ))
      (MvPolynomial.X false) = Polynomial.X :=
    borelLoopParamCenterHom_X_false F _
  have e1 : (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
      Polynomial.X =
      (MvPolynomial.X false : MvPolynomial Bool ℂ) •
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          (1 : BorelLoopCohomologyRing F ℂ)) := by
    have h1 : (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ))
        (MvPolynomial.X false) =
        (MvPolynomial.X false : MvPolynomial Bool ℂ) • (1 : BorelLoopCohomologyRing F ℂ) := by
      rw [Algebra.smul_def, mul_one]
    rw [TensorProduct.smul_tmul', ← hX, h1, TensorProduct.smul_tmul]
  rw [borelLoopToRational_apply, e1, TensorProduct.smul_tmul']
  simp [Algebra.smul_def]

/-- The denominator-one image of the constant equivariant parameter is
`localizedLambda`. -/
theorem borelLoopToRational_C_lambda :
    borelLoopToRational F (Polynomial.C (borelLambda F ℂ)) = localizedLambda F := by
  have hlam : (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ))
      (MvPolynomial.X true) = Polynomial.C (borelLambda F ℂ) :=
    borelLoopParamCenterHom_X_true F _
  have e1 : (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
      Polynomial.C (borelLambda F ℂ) =
      (MvPolynomial.X true : MvPolynomial Bool ℂ) •
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          (1 : BorelLoopCohomologyRing F ℂ)) := by
    have h1 : (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing F ℂ))
        (MvPolynomial.X true) =
        (MvPolynomial.X true : MvPolynomial Bool ℂ) • (1 : BorelLoopCohomologyRing F ℂ) := by
      rw [Algebra.smul_def, mul_one]
    rw [TensorProduct.smul_tmul', ← hlam, h1, TensorProduct.smul_tmul]
  rw [borelLoopToRational_apply, e1, TensorProduct.smul_tmul']
  simp [Algebra.smul_def, localizedLambda_def]

/-- Localized translation fixes the localized image of a constant ordinary
class. -/
theorem localizedBorelTranslate_hom_one (b : ℤ) (a : OrdinaryCohomologyRing F ℂ) :
    localizedBorelTranslate F htriv b
        (trivialActionLocalizedHom F htriv (1 ⊗ₜ[ℂ] a)) =
      trivialActionLocalizedHom F htriv (1 ⊗ₜ[ℂ] a) := by
  have hspec := trivialActionLocalizedHom_spec F htriv
  rw [← hspec.2.1, hspec.2.2.1]
  simp only [map_one]

/-- The localized translation sends `λ` to `λ − b z`. -/
theorem localizedBorelTranslate_lambda (b : ℤ) :
    localizedBorelTranslate F htriv b (localizedLambda F) =
      localizedLambda F - (b : ℂ) • localizedZ F := by
  have hspec := trivialActionLocalizedHom_spec F htriv
  have hlam : localizedLambda F =
      algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
          (MvPolynomial.X true)) := by
    rw [localizedLambda_def]
    exact (IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
      (MvPolynomial.X true)).symm
  have hs : ∀ s : HomogeneousParameterLocalization ℂ,
      algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ) s =
        trivialActionLocalizedEquiv F htriv (s ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) := by
    intro s
    rw [hspec.2.1, hspec.1,
      map_one, map_one]
    rfl
  have h6 : localizedBorelTranslate F htriv b
        (algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
          (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
            (MvPolynomial.X true))) =
      algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (homogeneousParameterTranslationAlgEquiv ℂ b
          (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
            (MvPolynomial.X true))) := by
    calc localizedBorelTranslate F htriv b
          (algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
            (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
              (MvPolynomial.X true)))
        = localizedBorelTranslate F htriv b (trivialActionLocalizedEquiv F htriv
            ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
              (MvPolynomial.X true)) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ))) := by rw [hs]
      _ = trivialActionLocalizedEquiv F htriv
            (homogeneousParameterTranslationAlgEquiv ℂ b
              (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
                (MvPolynomial.X true)) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) :=
          hspec.2.2.1 b _ 1
      _ = algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
            (homogeneousParameterTranslationAlgEquiv ℂ b
              (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
                (MvPolynomial.X true))) := (hs _).symm
  have htransT : homogeneousParameterTranslationAlgEquiv ℂ b
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
          (MvPolynomial.X true)) =
      algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (MvPolynomial.X true - MvPolynomial.C (b : ℂ) * MvPolynomial.X false) :=
    (homogeneousParameterTranslationAlgEquiv_apply ℂ b).2.1
  have hzloc : localizedZ F =
      algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
          (MvPolynomial.X false)) := by
    rw [localizedZ_def]
    exact (IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
      (MvPolynomial.X false)).symm
  rw [hlam, h6, htransT, hzloc]
  simp only [map_sub, map_mul]
  congr 1
  exact (congrArg (· * algebraMap (HomogeneousParameterLocalization ℂ)
      (LocalizedBorelLoopCohomology F ℂ)
      (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (MvPolynomial.X false)))
    ((IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
      (LocalizedBorelLoopCohomology F ℂ) (MvPolynomial.C (b : ℂ))).symm.trans
    (IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ)
      (LocalizedBorelLoopCohomology F ℂ) (b : ℂ)).symm)).trans
    (Algebra.smul_def (b : ℂ) _).symm

/-- The localized translation fixes `z`. -/
theorem localizedBorelTranslate_z (b : ℤ) :
    localizedBorelTranslate F htriv b (localizedZ F) = localizedZ F := by
  have hspec := trivialActionLocalizedHom_spec F htriv
  have hz : localizedZ F =
      algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
          (MvPolynomial.X false)) := by
    rw [localizedZ_def]
    exact (IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
      (MvPolynomial.X false)).symm
  have hs : ∀ s : HomogeneousParameterLocalization ℂ,
      algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ) s =
        trivialActionLocalizedEquiv F htriv (s ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) := by
    intro s
    rw [hspec.2.1, hspec.1,
      map_one, map_one]
    rfl
  have h6 : localizedBorelTranslate F htriv b
        (algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
          (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
            (MvPolynomial.X false))) =
      algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (homogeneousParameterTranslationAlgEquiv ℂ b
          (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
            (MvPolynomial.X false))) := by
    calc localizedBorelTranslate F htriv b
          (algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
            (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
              (MvPolynomial.X false)))
        = localizedBorelTranslate F htriv b (trivialActionLocalizedEquiv F htriv
            ((algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
              (MvPolynomial.X false)) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ))) := by rw [hs]
      _ = trivialActionLocalizedEquiv F htriv
            (homogeneousParameterTranslationAlgEquiv ℂ b
              (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
                (MvPolynomial.X false)) ⊗ₜ[ℂ] (1 : OrdinaryCohomologyRing F ℂ)) :=
          hspec.2.2.1 b _ 1
      _ = algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
            (homogeneousParameterTranslationAlgEquiv ℂ b
              (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
                (MvPolynomial.X false))) := (hs _).symm
  have htransz : homogeneousParameterTranslationAlgEquiv ℂ b
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
          (MvPolynomial.X false)) =
      algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (MvPolynomial.X false) :=
    (homogeneousParameterTranslationAlgEquiv_apply ℂ b).2.2.1
  rw [hz, h6, htransz, ← hz]

/-- The denominator-one image of a constant ordinary class is its image
under the trivial-action localized homomorphism. -/
theorem borelLoopToRational_C_ordinary (a : OrdinaryCohomologyRing F ℂ) :
    borelLoopToRational F (Polynomial.C (ordinaryToBorelCohomology F htriv a)) =
      trivialActionLocalizedHom F htriv (1 ⊗ₜ[ℂ] a) := by
  have hspec := trivialActionLocalizedHom_spec F htriv
  rw [hspec.1, borelLoopToRational_apply]

/-- Compatibility of the localized translation `λ ↦ λ − z` with the polynomial
translation `e^{−z∂λ}` under the denominator-one map. -/
theorem borelLoopToRational_localizedBorelTranslate_one
    (p : BorelLoopCohomologyRing F ℂ) :
    localizedBorelTranslate F htriv 1 (borelLoopToRational F p) =
      borelLoopToRational F (borelLoopLambdaTranslateNeg F htriv p) := by
  have hmul := borelLoopToRational_mul F
  have hpow := borelLoopToRational_pow F
  have hC : ∀ b : BorelCohomologyRing F ℂ,
      localizedBorelTranslate F htriv 1 (borelLoopToRational F (Polynomial.C b)) =
        borelLoopToRational F (borelLoopLambdaTranslateNeg F htriv (Polynomial.C b)) := by
    intro b
    obtain ⟨q, rfl⟩ := (borelTrivialActionPolynomialEquiv F htriv).surjective b
    induction q using Polynomial.induction_on with
    | C α =>
      rw [(borelTrivialActionPolynomialEquiv_spec F htriv).1 α,
        borelLoopLambdaTranslateNeg_C_ordinary,
        borelLoopToRational_C_ordinary F htriv α,
        localizedBorelTranslate_hom_one F htriv 1 α]
    | add q₁ q₂ ih₁ ih₂ =>
      simp only [map_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | monomial n α _ =>
      have hb : borelTrivialActionPolynomialEquiv F htriv
            (Polynomial.C α * Polynomial.X ^ (n + 1)) =
          ordinaryToBorelCohomology F htriv α * (borelLambda F ℂ) ^ (n + 1) := by
        simp [map_mul, map_pow, (borelTrivialActionPolynomialEquiv_spec F htriv).1 α,
          (borelTrivialActionPolynomialEquiv_spec F htriv).2]
      have hα : localizedBorelTranslate F htriv 1
            (borelLoopToRational F
              (Polynomial.C (ordinaryToBorelCohomology F htriv α))) =
          borelLoopToRational F (borelLoopLambdaTranslateNeg F htriv
            (Polynomial.C (ordinaryToBorelCohomology F htriv α))) := by
        rw [borelLoopLambdaTranslateNeg_C_ordinary,
          borelLoopToRational_C_ordinary F htriv α,
          localizedBorelTranslate_hom_one F htriv 1 α]
      have hlam : localizedBorelTranslate F htriv 1
            (borelLoopToRational F (Polynomial.C (borelLambda F ℂ))) =
          borelLoopToRational F (borelLoopLambdaTranslateNeg F htriv
            (Polynomial.C (borelLambda F ℂ))) := by
        rw [borelLoopToRational_C_lambda F, borelLoopLambdaTranslateNeg_C_lambda,
          map_sub, borelLoopToRational_X F, localizedBorelTranslate_lambda F htriv 1]
        simp only [borelLoopToRational_C_lambda F, borelLoopToRational_X F, Int.cast_neg,
          Int.cast_one]
        rw [one_smul]
      rw [hb, Polynomial.C_mul, Polynomial.C_pow]
      simp only [map_mul, map_pow]
      rw [hmul, hpow, hmul, hpow]
      simp only [map_mul, map_pow]
      rw [hα, hlam]
  induction p using Polynomial.induction_on with
  | C b => exact hC b
  | add p q hp hq =>
    simp only [map_add]
    rw [hp, hq]
  | monomial n b ih =>
    rw [pow_succ, ← mul_assoc, hmul, map_mul, ih, borelLoopToRational_X F,
      localizedBorelTranslate_z F htriv 1]
    conv_rhs => rw [map_mul (borelLoopLambdaTranslateNeg F htriv), borelLoopLambdaTranslateNeg_X]
    rw [← borelLoopToRational_X F, ← hmul]

/-- Compatibility of the localized translation `λ ↦ λ + z` with the polynomial
translation `e^{z∂λ}` under the denominator-one map. -/
theorem borelLoopToRational_localizedBorelTranslate_neg_one
    (p : BorelLoopCohomologyRing F ℂ) :
    localizedBorelTranslate F htriv (-1) (borelLoopToRational F p) =
      borelLoopToRational F (borelLoopLambdaTranslate F htriv p) := by
  have hmul := borelLoopToRational_mul F
  have hpow := borelLoopToRational_pow F
  have hC : ∀ b : BorelCohomologyRing F ℂ,
      localizedBorelTranslate F htriv (-1) (borelLoopToRational F (Polynomial.C b)) =
        borelLoopToRational F (borelLoopLambdaTranslate F htriv (Polynomial.C b)) := by
    intro b
    obtain ⟨q, rfl⟩ := (borelTrivialActionPolynomialEquiv F htriv).surjective b
    induction q using Polynomial.induction_on with
    | C α =>
      rw [(borelTrivialActionPolynomialEquiv_spec F htriv).1 α,
        borelLoopLambdaTranslate_C_ordinary,
        borelLoopToRational_C_ordinary F htriv α,
        localizedBorelTranslate_hom_one F htriv (-1) α]
    | add q₁ q₂ ih₁ ih₂ =>
      simp only [map_add] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]
    | monomial n α _ =>
      have hb : borelTrivialActionPolynomialEquiv F htriv
            (Polynomial.C α * Polynomial.X ^ (n + 1)) =
          ordinaryToBorelCohomology F htriv α * (borelLambda F ℂ) ^ (n + 1) := by
        simp [map_mul, map_pow, (borelTrivialActionPolynomialEquiv_spec F htriv).1 α,
          (borelTrivialActionPolynomialEquiv_spec F htriv).2]
      have hα : localizedBorelTranslate F htriv (-1)
            (borelLoopToRational F
              (Polynomial.C (ordinaryToBorelCohomology F htriv α))) =
          borelLoopToRational F (borelLoopLambdaTranslate F htriv
            (Polynomial.C (ordinaryToBorelCohomology F htriv α))) := by
        rw [borelLoopLambdaTranslate_C_ordinary,
          borelLoopToRational_C_ordinary F htriv α,
          localizedBorelTranslate_hom_one F htriv (-1) α]
      have hlam : localizedBorelTranslate F htriv (-1)
            (borelLoopToRational F (Polynomial.C (borelLambda F ℂ))) =
          borelLoopToRational F (borelLoopLambdaTranslate F htriv
            (Polynomial.C (borelLambda F ℂ))) := by
        rw [borelLoopToRational_C_lambda F, borelLoopLambdaTranslate_C_lambda,
          map_add, borelLoopToRational_X F, localizedBorelTranslate_lambda F htriv (-1)]
        simp only [borelLoopToRational_C_lambda F, borelLoopToRational_X F, Int.cast_neg,
          Int.cast_one]
        module
      rw [hb, Polynomial.C_mul, Polynomial.C_pow]
      simp only [map_mul, map_pow]
      rw [hmul, hpow, hmul, hpow]
      simp only [map_mul, map_pow]
      rw [hα, hlam]
  induction p using Polynomial.induction_on with
  | C b => exact hC b
  | add p q hp hq =>
    simp only [map_add]
    rw [hp, hq]
  | monomial n b ih =>
    rw [pow_succ, ← mul_assoc, hmul, map_mul, ih, borelLoopToRational_X F,
      localizedBorelTranslate_z F htriv (-1)]
    conv_rhs => rw [map_mul (borelLoopLambdaTranslate F htriv), borelLoopLambdaTranslate_X]
    rw [← borelLoopToRational_X F, ← hmul]

end HodgeAtoms
