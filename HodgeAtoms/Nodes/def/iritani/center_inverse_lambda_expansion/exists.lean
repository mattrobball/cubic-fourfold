module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.api
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.exists_general
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.exists_homogeneous
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api

public section

open CategoryTheory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms


/-- A pure tensor of a localized parameter fraction with an ordinary class has
an expansion at `1 / λ = 0`. -/
theorem centerInverseLambdaExpansion_exists_tmul (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (a : HomogeneousParameterLocalization ℂ) (h : OrdinaryCohomologyRing F ℂ),
      ∃ e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        CenterInverseLambdaExpansion F
          (trivialActionLocalizedEquiv F (fun _ _ => rfl) (a ⊗ₜ[ℂ] h)) e := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  have hmul : ∀ q₁ q₂ : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      (q₁ * q₂).eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
        q₁.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          q₂.eval₂ (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) := by
    intro q₁ q₂
    have hf : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
        Commute (fixedDivisorBorelLaurentEvaluation F a) (localizedLambda F) := by
      intro a
      rw [localizedLambda_def]
      exact (Algebra.commutes (MvPolynomial.X true) (fixedDivisorBorelLaurentEvaluation F a)).symm
    rw [← Polynomial.eval₂RingHom'_apply _ _ hf (q₁ * q₂),
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₁,
      ← Polynomial.eval₂RingHom'_apply _ _ hf q₂, map_mul]
  intro a h
  obtain ⟨⟨q, dsub⟩, hd⟩ := IsLocalization.mk'_surjective
    (Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}) a
  obtain ⟨s, hslead, hsval⟩ :=
    exists_polynomial_center_isUnit_leadingCoeff_value_eq_of_mem_closure F
      (dsub : MvPolynomial Bool ℂ) dsub.property
  obtain ⟨pq, hpq⟩ := exists_polynomial_value_eq_algebraMap F q
  have hunit_den : IsUnit ((s.map (Subalgebra.center ℂ
        (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))).val.toRingHom).eval₂
        (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F)) := by
    rw [hsval, IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
      (dsub : MvPolynomial Bool ℂ)]
    exact (IsLocalization.map_units (HomogeneousParameterLocalization ℂ) dsub).map _
  refine centerInverseLambdaExpansion_exists_of_denominator F _ s
    (pq * Polynomial.C (LaurentPolynomial.C h)) hslead hunit_den ?_
  have hvalp : (pq * Polynomial.C (LaurentPolynomial.C h)).eval₂
        (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
      algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ) q *
        embedOrdinaryToLocalized F h := by
    rw [hmul pq _, hpq, Polynomial.eval₂_C,
      (fixedDivisorBorelLaurentEvaluation_spec F).1]
  rw [hsval, hvalp]
  have hspec := trivialActionLocalizedHom_spec F (fun _ _ => rfl)
  have hx : trivialActionLocalizedEquiv F (fun _ _ => rfl) (a ⊗ₜ[ℂ] h) =
      a ⊗ₜ[MvPolynomial Bool ℂ]
        Polynomial.C (ordinaryToBorelCohomology F (fun _ _ => rfl) h) := by
    rw [hspec.2.1, hspec.1]
  have hembed : embedOrdinaryToLocalized F h =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        Polynomial.C (ordinaryToBorelCohomology F (fun _ _ => rfl) h) := by
    rw [embedOrdinaryToLocalized_spec.1 F h, hspec.1]
  have hleft_eq : algebraMap (MvPolynomial Bool ℂ)
        (LocalizedBorelLoopCohomology F ℂ) (dsub : MvPolynomial Bool ℂ) =
      algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
          (dsub : MvPolynomial Bool ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
        (1 : BorelLoopCohomologyRing F ℂ) := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have hright_eq : algebraMap (MvPolynomial Bool ℂ)
        (LocalizedBorelLoopCohomology F ℂ) q =
      algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) q
        ⊗ₜ[MvPolynomial Bool ℂ] (1 : BorelLoopCohomologyRing F ℂ) := by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
      (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)]
    simp [Algebra.TensorProduct.algebraMap_apply]
  rw [hx, hembed, hleft_eq, hright_eq, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul]
  have hda : algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
        (dsub : MvPolynomial Bool ℂ) * a =
      algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) q := by
    calc algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
            (dsub : MvPolynomial Bool ℂ) * a
        = a * algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
            (dsub : MvPolynomial Bool ℂ) := mul_comm _ _
      _ = algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) q := by
          rw [← hd]
          exact IsLocalization.mk'_spec _ _ _
  rw [hda, mul_one, one_mul]

/-- Every class in the localized Borel loop cohomology of a space with trivial
torus action has an expansion at `1 / λ = 0`. -/
@[blueprint "center_inverse_lambda_expansion.exists"]
theorem exists_centerInverseLambdaExpansion (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ x : LocalizedBorelLoopCohomology F ℂ,
      ∃ e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        CenterInverseLambdaExpansion F x e := by
  letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro x
  obtain ⟨t, rfl⟩ := (trivialActionLocalizedEquiv F (fun _ _ => rfl)).surjective x
  induction t using TensorProduct.inductionOn with
  | tmul a h => exact centerInverseLambdaExpansion_exists_tmul F a h
  | add u v ihu ihv =>
    obtain ⟨eu, heu⟩ := ihu
    obtain ⟨ev, hev⟩ := ihv
    refine ⟨eu + ev, ?_⟩
    have hhab := centerInverseLambdaExpansion_add_smul F _ _ eu ev 1 heu hev
    simpa using hhab

end HodgeAtoms
