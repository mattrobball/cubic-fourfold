module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_shifted_kirwan_matching.of_partial_fractions
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions.api
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fraction_presentation.api
public import HodgeAtoms.Nodes.«def».iritani.givental_shift_public.iritaniChernMultiplier
public import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda

public noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- The signed normal factor on `X` matches the partial-fraction denominator family
`-masterNormalFactorX X k`. -/
theorem baseModePartialFractionMatching (X : Over S) :
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) :=
      trivialTorusAction_continuousSMul (ComplexPoint X)
    ∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))ˣ),
      (∀ c, (units c).val.val = masterNormalFactorX X c) →
      ∀ (wX : LocalizedBorelLoopCohomology (ComplexPoint X) ℂ),
        FixedDivisorBorelPartialFractions (ComplexPoint X)
          (fun k => -masterNormalFactorX X (k.val : ℤ)) wX →
        FixedDivisorShiftedKirwanMatching (ComplexPoint X) none
          (masterNormalFactorX X) wX := by
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let : ContinuousSMul ℂˣ (ComplexPoint X) :=
    trivialTorusAction_continuousSMul (ComplexPoint X)
  intro units hunits wX hpf
  refine fixedDivisorShiftedKirwanMatching_of_partialFractions (ComplexPoint X) none
    (masterNormalFactorX X) units hunits ?_ wX hpf
  intro c
  rw [masterNormalFactorX_def]
  simp

/-- The shifted Kirwan value of a fixed restriction with partial fractions exists at
every shift. -/
theorem baseModeValueExists (X : Over S) :
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI : ContinuousSMul ℂˣ (ComplexPoint X) :=
      trivialTorusAction_continuousSMul (ComplexPoint X)
    ∀ (units : ℤ → (Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ))ˣ),
      (∀ c, (units c).val.val = masterNormalFactorX X c) →
      ∀ (wX : LocalizedBorelLoopCohomology (ComplexPoint X) ℂ),
        FixedDivisorBorelPartialFractions (ComplexPoint X)
          (fun k => -masterNormalFactorX X (k.val : ℤ)) wX →
        ∀ k : ℤ,
          ∃ value : LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint X) ℂ),
            RegularFixedDivisorKirwanValue (ComplexPoint X) 0
              ((iritaniChernMultiplier (R := Subring.center
                  (LocalizedBorelLoopCohomology (ComplexPoint X) ℂ)) units (-k)).1.1 *
                localizedBorelTranslate (ComplexPoint X) (fun _ _ => rfl) (-k) wX)
              value := by
  let : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  let : ContinuousSMul ℂˣ (ComplexPoint X) :=
    trivialTorusAction_continuousSMul (ComplexPoint X)
  intro units hunits wX hpf k
  have hpf0 := hpf
  rw [fixedDivisorBorelPartialFractions_apply (ComplexPoint X)] at hpf
  obtain ⟨p, a, hpa⟩ := hpf
  rw [fixedDivisorBorelPartialFractionPresentation_def] at hpa
  have hm := baseModePartialFractionMatching X units hunits wX hpf0
  rw [fixedDivisorShiftedKirwanMatching_iff] at hm
  obtain ⟨_, factor', hfac', hval⟩ := hm
  have hfactor_eq : factor' = units := by
    funext c
    apply Units.ext
    apply Subtype.ext
    exact (hfac' c).trans (hunits c).symm
  rw [hfactor_eq] at hval
  have hdenunit : ∀ kk ∈ a.support, IsUnit
      ((fun k : ℕ+ => -masterNormalFactorX X (k.val : ℤ)) kk) :=
    fun kk hk => hpa.1 kk hk
  have hfeq : wX = p.sum (fun n b => fixedDivisorBorelLaurentEvaluation (ComplexPoint X) b *
        localizedLambda (ComplexPoint X) ^ n) +
      a.sum (fun kk b => fixedDivisorBorelLaurentEvaluation (ComplexPoint X) b *
        Ring.inverse ((fun k : ℕ+ => -masterNormalFactorX X (k.val : ℤ)) kk)) := hpa.2
  refine ⟨fixedDivisorOrdinaryDiscreteMode (ComplexPoint X) none p a (-k), ?_⟩
  simpa using ((hval p a hdenunit hfeq).2 (-k)
    (fixedDivisorOrdinaryDiscreteMode (ComplexPoint X) none p a (-k))).mpr rfl

end HodgeAtoms
