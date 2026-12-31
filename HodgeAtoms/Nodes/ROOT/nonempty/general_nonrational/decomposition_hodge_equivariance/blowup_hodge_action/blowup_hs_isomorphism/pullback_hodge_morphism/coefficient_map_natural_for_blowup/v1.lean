module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.coefficient_map_public.rationalToComplexBettiCoefficients

/-!
# Coefficient map natural for blowup

Coefficient extension `j : H^*(-;ℚ) → H^*(-;ℂ)` commutes with pullback on singular cohomology
(Tau Ceti `TopCat.singularCohomologyMap`), and so does its `ℂ`-linear tensor extension
`β : H^*(-;ℚ) ⊗[ℚ] ℂ → H^*(-;ℂ)`: `f^*_ℂ ∘ j_S = j_T ∘ f^*_ℚ` and
`β_T ∘ (f^*_ℚ ⊗ id_ℂ) = f^*_ℂ ∘ β_S` for every continuous `f : T → S` and every degree; and
`β (x ⊗ z) = z • j x`.

Both `j` and `β` are those of `HodgeAtoms.rationalToComplexBettiCoefficients`, where `j` is the
change of coefficients `HodgeAtoms.singularCoefficientChange` along `ℚ → ℂ`. The `j` equality is
the naturality of the change of coefficients
(`HodgeAtoms.singularCoefficientChange_naturality`); the `β` equality follows by tensor
induction from `β (x ⊗ₜ z) = z • j x` and the `ℂ`-linearity of `f^*_ℂ`.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct

universe u

namespace HodgeAtoms

/-- Coefficient extension is natural with respect to pullback on singular cohomology, for the
direct map `j : Hⁿ(-;ℚ) → Hⁿ(-;ℂ)` and for its `ℂ`-linear tensor extension
`β : Hⁿ(-;ℚ) ⊗[ℚ] ℂ → Hⁿ(-;ℂ)`, which satisfies `β (x ⊗ₜ z) = z • j x`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.coefficient_map_natural_for_blowup.v1"]
theorem coefficient_map_natural_for_blowup {T S : TopCat.{u}} (f : T ⟶ S) :
    let R := ModuleCat.restrictScalars.{u} (algebraMap ℚ ℂ)
    let BQ := ModuleCat.of ℚ (ULift.{u} ℚ)
    let BC := ModuleCat.of ℂ (ULift.{u} ℂ)
    let fQ := fun n => TopCat.singularCohomologyMap (R := BQ) (k := ℚ) (M := BQ) f n
    let fC := fun n => TopCat.singularCohomologyMap (R := BC) (k := ℂ) (M := BC) f n
    let j := fun (W : TopCat.{u}) => (rationalToComplexBettiCoefficients W).1.2.1
    let β := fun (W : TopCat.{u}) => (rationalToComplexBettiCoefficients W).1.2.2
    (∀ n, fQ n ≫ j T n = j S n ≫ R.map (fC n)) ∧
    (∀ n (w : S.singularCohomology BQ ℚ BQ n ⊗[ℚ] ℂ),
      β T n (TensorProduct.map (fQ n).hom LinearMap.id w) = (fC n).hom (β S n w)) ∧
    (∀ (W : TopCat.{u}) n (x : W.singularCohomology BQ ℚ BQ n) (z : ℂ),
      β W n (x ⊗ₜ[ℚ] z) = z • ((j W n).hom x : W.singularCohomology BC ℂ BC n)) := by
  intro R BQ BC fQ fC j β
  have hj : ∀ (W : TopCat.{u}) n,
      j W n = (singularCoefficientChange (algebraMap ℚ ℂ) W).1.2 n :=
    fun W n => (rationalToComplexBettiCoefficients W).2.2.1 n
  have hbeta : ∀ (W : TopCat.{u}) n (x : W.singularCohomology BQ ℚ BQ n) (z : ℂ),
      β W n (x ⊗ₜ[ℚ] z) = z • ((j W n).hom x : W.singularCohomology BC ℂ BC n) :=
    fun W n x z => (rationalToComplexBettiCoefficients W).2.2.2 n x z
  have h1 : ∀ n, fQ n ≫ j T n = j S n ≫ R.map (fC n) := by
    intro n
    rw [hj, hj]
    exact (singularCoefficientChange_naturality (algebraMap ℚ ℂ) f).2 n
  refine ⟨h1, fun n w => ?_, hbeta⟩
  induction w using TensorProduct.inductionOn with
  | tmul x z =>
    refine (hbeta T n ((fQ n).hom x) z).trans ?_
    refine Eq.trans ?_ (congrArg (fC n).hom (hbeta S n x z)).symm
    refine Eq.trans ?_ (map_smul (fC n).hom z _).symm
    exact congrArg (z • ·) (congrArg (fun h => h.hom x) (h1 n))
  | add a b ha hb =>
    refine (congrArg (β T n) (map_add _ a b)).trans ?_
    refine (map_add (β T n) _ _).trans ?_
    refine (congrArg₂ (· + ·) ha hb).trans ?_
    refine Eq.trans ?_ (congrArg (fC n).hom (map_add (β S n) a b)).symm
    exact ((fC n).hom.map_add _ _).symm

end HodgeAtoms
