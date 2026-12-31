module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions
import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.special_clause
import HodgeAtoms.Nodes.«def».iritani.master_fixed_divisor_euler_classes.clause6_infinity
import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.restriction_compat
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.infinity_component
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.translate_rational
import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.exceptional_z.normal_factor

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterEquivariantTarget X I
local notation "F[" X "," I "]" => ComplexPoint (W[X, I]).over
local notation "L[" X "," I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ

/-- Pairing the localization of a Gysin pushforward from the special fixed component `X̃` or the
infinity component `X` with the localization of the unit gives the localized integral over that
component. On the component itself the restriction is its normal Euler class times the class,
which cancels the inverse Euler class; on the other components the restriction is zero. -/
theorem masterLocalizedPairing_masterBorelSupportGysin_one
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    (∀ x : BorelCohomologyRing (ComplexPoint Blc[X.over, I]) ℂ,
      masterLocalizedPairing X I r hr hcodim g
          (borelLoopToRational F[X, I] (Polynomial.C
            ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).1 x)))
          (borelLoopToRational F[X, I] (Polynomial.C 1)) =
        masterComponentIntegralXt X I
          (borelLoopToRational (ComplexPoint Blc[X.over, I]) (Polynomial.C x))) ∧
    (∀ a : BorelCohomologyRing (ComplexPoint X.over) ℂ,
      masterLocalizedPairing X I r hr hcodim g
          (borelLoopToRational F[X, I] (Polynomial.C
            ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.1 a)))
          (borelLoopToRational F[X, I] (Polynomial.C 1)) =
        masterComponentIntegralX X
          (borelLoopToRational (ComplexPoint X.over) (Polynomial.C a))) := by
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  let Sgys := masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g
  let ρ := masterBorelRestriction (R := ℂ) X.over I g
  have hmapC : ∀ {Y₁ Y₂ : Type} [TopologicalSpace Y₁] [MulAction ℂˣ Y₁]
      [ContinuousSMul ℂˣ Y₁] [TopologicalSpace Y₂] [MulAction ℂˣ Y₂]
      [ContinuousSMul ℂˣ Y₂]
      (L : BorelCohomologyRing Y₁ ℂ →ₗ[ℂ] BorelCohomologyRing Y₂ ℂ)
      (a : BorelCohomologyRing Y₁ ℂ),
      borelLoopMap L (Polynomial.C a) = Polynomial.C (L a) := by
    intro Y₁ Y₂ _ _ _ _ _ _ L a
    refine Polynomial.ext fun n => ?_
    rw [borelLoopMap_coeff, Polynomial.coeff_C, Polynomial.coeff_C]
    split_ifs
    · rfl
    · exact map_zero L
  have hres : ∀ w : BorelCohomologyRing F[X, I] ℂ,
      masterBorelRestrictionHom X.over I g
          (borelLoopToRational F[X, I] (Polynomial.C w)) =
        (borelLoopToRational (ComplexPoint X.over)
            (Polynomial.C ((ρ w).1)),
         borelLoopToRational (ComplexPoint Zc[X.over, I])
            (Polynomial.C ((ρ w).2.1)),
         borelLoopToRational (ComplexPoint Blc[X.over, I])
            (Polynomial.C ((ρ w).2.2))) := by
    intro w
    rw [masterBorelRestrictionHom_borelLoopToRational]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst]
      let L : BorelCohomologyRing F[X, I] ℂ →ₗ[ℂ]
          BorelCohomologyRing (ComplexPoint X.over) ℂ :=
        ((AlgHom.fst ℂ (BorelCohomologyRing (ComplexPoint X.over) ℂ)
            (BorelCohomologyRing (ComplexPoint Zc[X.over, I]) ℂ ×
              BorelCohomologyRing (ComplexPoint Blc[X.over, I]) ℂ)).comp
          ρ).toLinearMap
      change borelLoopToRational (ComplexPoint X.over)
          (borelLoopMap L (Polynomial.C w)) =
        borelLoopToRational (ComplexPoint X.over) (Polynomial.C ((ρ w).1))
      rw [hmapC L w]
      rfl
    · simp only [Prod.snd, Prod.fst]
      let L : BorelCohomologyRing F[X, I] ℂ →ₗ[ℂ]
          BorelCohomologyRing (ComplexPoint Zc[X.over, I]) ℂ :=
        ((AlgHom.fst ℂ (BorelCohomologyRing (ComplexPoint Zc[X.over, I]) ℂ)
            (BorelCohomologyRing (ComplexPoint Blc[X.over, I]) ℂ)).comp
          ((AlgHom.snd ℂ (BorelCohomologyRing (ComplexPoint X.over) ℂ)
              (BorelCohomologyRing (ComplexPoint Zc[X.over, I]) ℂ ×
                BorelCohomologyRing (ComplexPoint Blc[X.over, I]) ℂ)).comp
            ρ)).toLinearMap
      change borelLoopToRational (ComplexPoint Zc[X.over, I])
          (borelLoopMap L (Polynomial.C w)) =
        borelLoopToRational (ComplexPoint Zc[X.over, I]) (Polynomial.C ((ρ w).2.1))
      rw [hmapC L w]
      rfl
    · simp only [Prod.snd]
      let L : BorelCohomologyRing F[X, I] ℂ →ₗ[ℂ]
          BorelCohomologyRing (ComplexPoint Blc[X.over, I]) ℂ :=
        ((AlgHom.snd ℂ (BorelCohomologyRing (ComplexPoint Zc[X.over, I]) ℂ)
            (BorelCohomologyRing (ComplexPoint Blc[X.over, I]) ℂ)).comp
          ((AlgHom.snd ℂ (BorelCohomologyRing (ComplexPoint X.over) ℂ)
              (BorelCohomologyRing (ComplexPoint Zc[X.over, I]) ℂ ×
                BorelCohomologyRing (ComplexPoint Blc[X.over, I]) ℂ)).comp
            ρ)).toLinearMap
      change borelLoopToRational (ComplexPoint Blc[X.over, I])
          (borelLoopMap L (Polynomial.C w)) =
        borelLoopToRational (ComplexPoint Blc[X.over, I]) (Polynomial.C ((ρ w).2.2))
      rw [hmapC L w]
      rfl
  have hres1 : masterBorelRestrictionHom X.over I g
      (borelLoopToRational F[X, I] (Polynomial.C 1)) = 1 := by
    have h1 : (borelLoopToRational F[X, I] (Polynomial.C 1) : L[X, I]) = 1 := by
      rw [borelLoopToRational_apply, Polynomial.C_1]
      exact Algebra.TensorProduct.one_def.symm
    rw [h1]
    exact map_one _
  have hcenter_cancel : ∀ {R : Type} [Ring R] (u : (Subring.center R)ˣ)
      (x e : R), u.val.val = e → (e * x) * 1 * (u⁻¹).val.val = x := by
    intro R _ u x e he
    have hcomm : e * x = x * e := by
      rw [← he]
      exact (Subring.mem_center_iff.mp u.val.property x).symm
    have hprod : u.val.val * (u⁻¹).val.val = 1 := by
      have h : (u * u⁻¹).val.val = 1 := by rw [mul_inv_cancel]; rfl
      rw [Units.val_mul, Subring.coe_mul] at h
      exact h
    calc
      (e * x) * 1 * (u⁻¹).val.val = (e * x) * (u⁻¹).val.val := by rw [mul_one]
      _ = (x * e) * (u⁻¹).val.val := by rw [hcomm]
      _ = x * (e * (u⁻¹).val.val) := by rw [mul_assoc]
      _ = x * (u.val.val * (u⁻¹).val.val) := by rw [he]
      _ = x * 1 := by rw [hprod]
      _ = x := by rw [mul_one]
  constructor
  · intro x
    have hzero := masterBorelSupportGysin_fst_restriction_eq_zero X.over I r hr hcodim g x
    have heuler := masterBorelSupportGysin_fst_restriction_eq_lambda_sub_mul
      X.over I r hr hcodim g x
    rw [masterLocalizedPairing_apply, hres (Sgys.1 x), hres1]
    simp only [Prod.fst_one, Prod.snd_one]
    rw [hzero.1, hzero.2, heuler]
    simp only [map_zero, zero_mul, mul_zero, zero_add, add_zero, one_mul]
    let O := ordinaryToBorelCohomology (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl)
    let D : OrdinaryCohomologyRing (ComplexPoint Blc[X.over, I]) ℂ :=
      DirectSum.of (fun k : ℕ => ((TopCat.of (ComplexPoint Blc[X.over, I])).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) 2
        (masterExceptionalDivisorClass X.over I g)
    have hOD : borelLoopToRational (ComplexPoint Blc[X.over, I]) (Polynomial.C (O D)) =
        embedOrdinaryToLocalized (ComplexPoint Blc[X.over, I]) D := by
      refine (borelLoopToRational_C_ordinary (ComplexPoint Blc[X.over, I])
        (fun _ _ => rfl) D).trans ?_
      exact (embedOrdinaryToLocalized_spec.1 (ComplexPoint Blc[X.over, I]) D).symm
    have hloc : borelLoopToRational (ComplexPoint Blc[X.over, I])
          (Polynomial.C ((borelLambda (ComplexPoint Blc[X.over, I]) ℂ - O D) * x)) =
        (localizedLambda (ComplexPoint Blc[X.over, I]) -
            embedOrdinaryToLocalized (ComplexPoint Blc[X.over, I]) D) *
          borelLoopToRational (ComplexPoint Blc[X.over, I]) (Polynomial.C x) := by
      rw [Polynomial.C_mul, borelLoopToRational_mul, Polynomial.C_sub, map_sub,
        borelLoopToRational_C_lambda, hOD]
    let u := seidelNormalFactorXtUnit X.over I r hr hcodim g 0
    have huval : u.val.val =
        localizedLambda (ComplexPoint Blc[X.over, I]) -
          embedOrdinaryToLocalized (ComplexPoint Blc[X.over, I]) D := by
      have hval : u.val.val = masterNormalFactorXt X.over I g 0 := by
        dsimp only [u]
        rw [seidelNormalFactorXtUnit_def]
        exact congrArg
          (fun z : Subring.center
            (LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ) =>
              (z : LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ))
          (IsUnit.unit_spec
            (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g 0).2.2.2.choose_spec)
      have hspec := (embedOrdinaryToLocalized_spec).2.2 X.over I g 0
      refine hval.trans (hspec.trans ?_)
      rw [Int.cast_zero, zero_smul, add_zero, sub_eq_add_neg, add_comm]
    rw [hloc, ← huval]
    rw [hcenter_cancel u (borelLoopToRational (ComplexPoint Blc[X.over, I]) (Polynomial.C x))
      u.val.val rfl]
  · intro a
    have hzero := masterBorelSupportGysin_snd_fst_restriction_eq_zero
      X.over I r hr hcodim g a
    have heuler := masterBorelSupportGysin_snd_fst_restriction_eq_neg_lambda_mul
      X.over I r hr hcodim g a
    rw [masterLocalizedPairing_apply, hres (Sgys.2.1 a), hres1]
    simp only [Prod.fst_one, Prod.snd_one]
    rw [hzero.1, hzero.2, heuler]
    simp only [map_zero, zero_mul, mul_zero, zero_add, add_zero, one_mul]
    have hloc : borelLoopToRational (ComplexPoint X.over)
          (Polynomial.C ((-borelLambda (ComplexPoint X.over) ℂ) * a)) =
        (-localizedLambda (ComplexPoint X.over)) *
          borelLoopToRational (ComplexPoint X.over) (Polynomial.C a) := by
      rw [Polynomial.C_mul, Polynomial.C_neg, borelLoopToRational_mul, map_neg,
        borelLoopToRational_C_lambda]
    let u := seidelNormalFactorXUnit X.over I r hr hcodim g 0
    have huval : u.val.val = -localizedLambda (ComplexPoint X.over) := by
      have hval : u.val.val = masterNormalFactorX X.over 0 := by
        dsimp only [u]
        rw [seidelNormalFactorXUnit_def]
        exact congrArg
          (fun z : Subring.center
            (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ) =>
              (z : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))
          (IsUnit.unit_spec
            (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g 0).1.choose_spec)
      rw [hval, masterNormalFactorX_def]
      simp
    rw [hloc, ← huval]
    rw [hcenter_cancel u (borelLoopToRational (ComplexPoint X.over) (Polynomial.C a))
      u.val.val rfl]

end HodgeAtoms
