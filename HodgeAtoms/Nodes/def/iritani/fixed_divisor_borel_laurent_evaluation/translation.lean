module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.homogeneousParameterTranslationAlgEquiv.api

public noncomputable section

open CategoryTheory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- On a fixed component, translation in `λ` fixes the ordinary Laurent coefficients
and sends `λ` to `λ - b z`. -/
theorem localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation (F : Type)
    [TopologicalSpace F] (b : ℤ) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    (∀ x : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
      localizedBorelTranslate F (fun _ _ => rfl) b (fixedDivisorBorelLaurentEvaluation F x) =
        fixedDivisorBorelLaurentEvaluation F x) ∧
    localizedBorelTranslate F (fun _ _ => rfl) b (localizedLambda F) =
      localizedLambda F - (b : ℂ) • localizedZ F := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  have spec := trivialActionLocalizedHom_spec F (fun _ _ => rfl)
  have htr := homogeneousParameterTranslationAlgEquiv_apply ℂ b
  have halg := spec.2.2.2.2.2.1 b
  constructor
  · let D := Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}
    let u : (HomogeneousParameterLocalization ℂ)ˣ :=
      (IsLocalization.map_units (S := HomogeneousParameterLocalization ℂ)
        (⟨X false, Submonoid.subset_closure ⟨X_ne_zero false, 1, isHomogeneous_X ℂ false⟩⟩ :
          D)).unit
    have hu : Units.map (homogeneousParameterTranslationAlgEquiv ℂ b).toRingEquiv.toRingHom.toMonoidHom
        u = u := by
      apply Units.ext
      change homogeneousParameterTranslationAlgEquiv ℂ b (u : HomogeneousParameterLocalization ℂ) = u
      rw [show (u : HomogeneousParameterLocalization ℂ) =
        algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (X false) from
          IsUnit.unit_spec _]
      exact htr.2.2.1
    have hzpow : ∀ m : ℤ, homogeneousParameterTranslationAlgEquiv ℂ b
        ((u ^ m : (HomogeneousParameterLocalization ℂ)ˣ) : HomogeneousParameterLocalization ℂ) =
        ((u ^ m : (HomogeneousParameterLocalization ℂ)ˣ) : HomogeneousParameterLocalization ℂ) := by
      intro m
      have h := map_zpow (Units.map
        (homogeneousParameterTranslationAlgEquiv ℂ b).toRingEquiv.toRingHom.toMonoidHom) u m
      rw [hu] at h
      exact congrArg (fun w : (HomogeneousParameterLocalization ℂ)ˣ =>
        (w : HomogeneousParameterLocalization ℂ)) h
    have hembed : ∀ h : OrdinaryCohomologyRing F ℂ,
        localizedBorelTranslate F (fun _ _ => rfl) b (embedOrdinaryToLocalized F h) =
          embedOrdinaryToLocalized F h := by
      intro h
      have h1 : embedOrdinaryToLocalized F h =
          trivialActionLocalizedEquiv F (fun _ _ => rfl)
            ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[ℂ] h) := by
        rw [embedOrdinaryToLocalized_spec.1 F h]
        exact (spec.2.1 _).symm
      rw [h1, spec.2.2.1, map_one]
    intro x
    induction x using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | C_mul_T m a =>
      rw [map_mul, map_mul, (fixedDivisorBorelLaurentEvaluation_spec F).1,
        (fixedDivisorBorelLaurentEvaluation_spec F).2.1, hembed, halg, hzpow]
  · have hlam : localizedLambda F = algebraMap (HomogeneousParameterLocalization ℂ)
        (LocalizedBorelLoopCohomology F ℂ)
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (X true)) := by
      rw [localizedLambda_def]
      exact IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
        (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ) (X true)
    have hz : localizedZ F = algebraMap (HomogeneousParameterLocalization ℂ)
        (LocalizedBorelLoopCohomology F ℂ)
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (X false)) := by
      rw [localizedZ_def]
      exact IsScalarTower.algebraMap_apply (MvPolynomial Bool ℂ)
        (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ) (X false)
    have hC : algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (C (b : ℂ)) =
        algebraMap ℂ (HomogeneousParameterLocalization ℂ) (b : ℂ) := by
      rw [← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply ℂ (MvPolynomial Bool ℂ)
          (HomogeneousParameterLocalization ℂ)]
    rw [hlam, hz, halg, htr.2.1, map_sub, map_sub, map_mul, map_mul, hC]
    refine congrArg₂ (· - ·) rfl (Eq.trans ?_
      (IsScalarTower.algebraMap_smul (HomogeneousParameterLocalization ℂ) (b : ℂ) _))
    exact (Algebra.smul_def _ _).symm

end HodgeAtoms
