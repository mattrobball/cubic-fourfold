module

public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
import all HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation

public noncomputable section

open CategoryTheory MvPolynomial

namespace HodgeAtoms

/-- `fixedDivisorBorelLaurentEvaluation` sends constant Laurent polynomials to
`embedOrdinaryToLocalized`, sends `T n` to the `n`-th integer power of the unit `z` in
`HomogeneousParameterLocalization ℂ`, and sends `T (n : ℤ)` to `algebraMap (X false) ^ n`. -/
theorem fixedDivisorBorelLaurentEvaluation_spec (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let D := Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n}
    let z : D := ⟨X false, Submonoid.subset_closure ⟨X_ne_zero false, 1, isHomogeneous_X ℂ false⟩⟩
    let unit : (HomogeneousParameterLocalization ℂ)ˣ :=
      (IsLocalization.map_units (S := HomogeneousParameterLocalization ℂ) z).unit
    (∀ a : OrdinaryCohomologyRing F ℂ,
      fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.C a) =
        embedOrdinaryToLocalized F a) ∧
    (∀ n : ℤ,
      fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T n) =
        algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
          ((unit ^ n : (HomogeneousParameterLocalization ℂ)ˣ) : HomogeneousParameterLocalization ℂ)) ∧
    (∀ n : ℕ,
      fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (n : ℤ)) =
        (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ) (X false)) ^ n) := by
  dsimp only
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  have hC : ∀ a : OrdinaryCohomologyRing F ℂ,
      fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.C a) =
        embedOrdinaryToLocalized F a := by
    intro a
    unfold fixedDivisorBorelLaurentEvaluation
    exact (AddMonoidAlgebra.liftNCRingHom_single _ _ _ (0 : ℤ) a).trans (by simp; exact mul_one _)
  have hT : ∀ n : ℤ,
      fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T n) =
        algebraMap (HomogeneousParameterLocalization ℂ) (LocalizedBorelLoopCohomology F ℂ)
          (((IsLocalization.map_units (S := HomogeneousParameterLocalization ℂ)
            (⟨X false, Submonoid.subset_closure ⟨X_ne_zero false, 1, isHomogeneous_X ℂ false⟩⟩ :
              Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})).unit ^ n :
            (HomogeneousParameterLocalization ℂ)ˣ) : HomogeneousParameterLocalization ℂ) := by
    intro n
    unfold fixedDivisorBorelLaurentEvaluation
    exact (AddMonoidAlgebra.liftNCRingHom_single _ _ _ n (1 : OrdinaryCohomologyRing F ℂ)).trans (by simp)
  have hTnat : ∀ n : ℕ,
      fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (n : ℤ)) =
        (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ) (X false)) ^ n := by
    intro n
    rw [hT (n : ℤ)]
    have hpow :
        (((IsLocalization.map_units (S := HomogeneousParameterLocalization ℂ)
            (⟨X false, Submonoid.subset_closure ⟨X_ne_zero false, 1, isHomogeneous_X ℂ false⟩⟩ :
              Submonoid.closure {p : MvPolynomial Bool ℂ | p ≠ 0 ∧ ∃ n : ℕ, p.IsHomogeneous n})).unit ^ (n : ℤ) :
            (HomogeneousParameterLocalization ℂ)ˣ) : HomogeneousParameterLocalization ℂ) =
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) (X false)) ^ n := by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    rw [hpow, map_pow]
    rfl
  exact ⟨hC, hT, hTnat⟩

end HodgeAtoms
