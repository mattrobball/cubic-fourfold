module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin
public import HodgeAtoms.Nodes.def.iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.def.iritani.master_borel_restriction_public.masterBorelRestriction
import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.def.iritani.master_borel_support_restrictions
import HodgeAtoms.Nodes.def.iritani.master_fixed_divisor_euler_classes.clause6_infinity
import HodgeAtoms.Nodes.def.iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.leading.restriction_compat
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.leading.infinity_component
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.leading.translate_rational
import HodgeAtoms.Nodes.def.iritani.borel_loop_map
import HodgeAtoms.Nodes.def.iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.def.iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.def.iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
import HodgeAtoms.Nodes.def.iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.def.iritani.seidel_section_factor.normal_factor_units
import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv_public.trivialActionLocalizedHom.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.leading.exceptional_z.normal_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.api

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

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- Multiplying the localized pairing with the unit on the center support Gysin class by the
torus parameter equals the localized center integral minus the localized infinity integral of
the restriction of that class. -/
@[blueprint "HodgeAtoms.masterLocalizedPairing_center_lambda"]
theorem masterLocalizedPairing_center_lambda :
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
    ∀ c : BorelCohomologyRing (ComplexPoint Zc[X.over, I]) ℂ,
      algebraMap P A (MvPolynomial.X true) *
          masterLocalizedPairing X I r hr hcodim g
            (borelLoopToRational F[X, I] (Polynomial.C
              ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.2 c)))
            (borelLoopToRational F[X, I] (Polynomial.C 1)) =
        masterComponentIntegralZ X I
            (borelLoopToRational (ComplexPoint Zc[X.over, I]) (Polynomial.C c)) -
          masterComponentIntegralX X
            (borelLoopToRational (ComplexPoint X.over) (Polynomial.C
              ((masterBorelRestriction (R := ℂ) X.over I g
                ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.2 c)).1))) := by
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
  intro c
  let t : A := algebraMap P A (MvPolynomial.X true)
  let rX : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ :=
    borelLoopToRational (ComplexPoint X.over) (Polynomial.C ((ρ (Sgys.2.2 c)).1))
  let rZ : LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ :=
    borelLoopToRational (ComplexPoint Zc[X.over, I]) (Polynomial.C ((ρ (Sgys.2.2 c)).2.1))
  let rXt : LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ :=
    borelLoopToRational (ComplexPoint Blc[X.over, I]) (Polynomial.C ((ρ (Sgys.2.2 c)).2.2))
  let bZc : LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ :=
    borelLoopToRational (ComplexPoint Zc[X.over, I]) (Polynomial.C c)
  have hR := masterBorelSupportRestrictions X.over I r hr hcodim g
  have hXt_zero : (ρ (Sgys.2.2 c)).2.2 = 0 := hR.2.2.1 c
  have hZ_mul := hR.2.2.2.2.1 c
  rw [masterLocalizedPairing_apply, hres (Sgys.2.2 c), hres1]
  simp only [Prod.fst_one, Prod.snd_one]
  change t * (masterComponentIntegralX X
        (rX * 1 * ((seidelNormalFactorXUnit X.over I r hr hcodim g 0)⁻¹).val.val) +
      masterComponentIntegralZ X I
        (rZ * 1 * (((seidelNormalFactorZNegUnit X.over I r hr hcodim g 0) *
          (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0))⁻¹).val.val) +
      masterComponentIntegralXt X I
        (rXt * 1 * ((seidelNormalFactorXtUnit X.over I r hr hcodim g 0)⁻¹).val.val)) =
    masterComponentIntegralZ X I bZc - masterComponentIntegralX X rX
  have hXring : ∀ x : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ,
      t • (x * 1 * ((seidelNormalFactorXUnit X.over I r hr hcodim g 0)⁻¹).val.val) = -x := by
    intro x
    let u := seidelNormalFactorXUnit X.over I r hr hcodim g 0
    have huXval : u.val.val = -localizedLambda (ComplexPoint X.over) := by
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
    have hlamX : algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ) t =
        localizedLambda (ComplexPoint X.over) := by
      dsimp only [t]
      rw [localizedLambda_def]
      exact (IsScalarTower.algebraMap_apply P A
        (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ)
        (MvPolynomial.X true)).symm
    have hneg : -u.val.val = localizedLambda (ComplexPoint X.over) := by
      rw [huXval, neg_neg]
    have hlam_eq : algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ) t =
        -u.val.val := hlamX.trans hneg.symm
    have hcancel := hcenter_cancel u x u.val.val rfl
    change t • (x * 1 * (u⁻¹).val.val) = -x
    calc
      t • (x * 1 * (u⁻¹).val.val)
          = algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ) t *
              (x * 1 * (u⁻¹).val.val) := by
              exact Algebra.smul_def t (x * 1 * (u⁻¹).val.val)
      _ = algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ) t *
              (x * (u⁻¹).val.val) := by rw [mul_one]
      _ = (-u.val.val) * (x * (u⁻¹).val.val) := by rw [hlam_eq]
      _ = -(u.val.val * (x * (u⁻¹).val.val)) := by
              exact neg_mul u.val.val (x * (u⁻¹).val.val)
      _ = -((u.val.val * x) * (u⁻¹).val.val) := by rw [← mul_assoc]
      _ = -((u.val.val * x) * 1 * (u⁻¹).val.val) := by rw [mul_one]
      _ = -x := by rw [hcancel]
  have hXterm : t * masterComponentIntegralX X
        (rX * 1 * ((seidelNormalFactorXUnit X.over I r hr hcodim g 0)⁻¹).val.val) =
      - masterComponentIntegralX X rX := by
    rw [← smul_eq_mul, ← (masterComponentIntegralX X).map_smul, hXring rX, map_neg]
  let eNeg := seidelNormalFactorZNegUnit X.over I r hr hcodim g 0
  let ePos := seidelNormalFactorZPosUnit X.over I r hr hcodim g 0
  let uZ := eNeg * ePos
  have hNeg := seidelNormalFactorZNegUnit_zero_val_eq_borelLoop X I r hr hcodim g
  have hPos := seidelNormalFactorZPosUnit_zero_val_eq_borelLoop X I r hr hcodim g
  have hrZ_eq : rZ = eNeg.val.val * bZc := by
    dsimp only [rZ]
    rw [hZ_mul, Polynomial.C_mul, borelLoopToRational_mul]
    dsimp only [eNeg, bZc]
    rw [← hNeg]
  have hZring : t • (rZ * 1 * ((uZ)⁻¹).val.val) = bZc := by
    have hlamZ : algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ) t =
        localizedLambda (ComplexPoint Zc[X.over, I]) := by
      dsimp only [t]
      rw [localizedLambda_def]
      exact (IsScalarTower.algebraMap_apply P A
        (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ)
        (MvPolynomial.X true)).symm
    have hPcomm : ∀ x : LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ,
        ePos.val.val * x = x * ePos.val.val := fun x =>
      (Subring.mem_center_iff.mp ePos.val.property x).symm
    have huZ_val : uZ.val.val = eNeg.val.val * ePos.val.val := by
      dsimp only [uZ]
      rw [Units.val_mul, Subring.coe_mul]
    have hrearr : ePos.val.val * ((eNeg.val.val * bZc) * (uZ⁻¹).val.val) =
        (uZ.val.val * bZc) * (uZ⁻¹).val.val := by
      calc
        ePos.val.val * ((eNeg.val.val * bZc) * (uZ⁻¹).val.val)
            = (ePos.val.val * (eNeg.val.val * bZc)) * (uZ⁻¹).val.val :=
              (mul_assoc _ _ _).symm
        _ = ((ePos.val.val * eNeg.val.val) * bZc) * (uZ⁻¹).val.val :=
              congrArg (fun y => y * (uZ⁻¹).val.val)
                (mul_assoc ePos.val.val eNeg.val.val bZc).symm
        _ = ((eNeg.val.val * ePos.val.val) * bZc) * (uZ⁻¹).val.val :=
              congrArg (fun y => (y * bZc) * (uZ⁻¹).val.val) (hPcomm eNeg.val.val)
        _ = (uZ.val.val * bZc) * (uZ⁻¹).val.val :=
              congrArg (fun y => (y * bZc) * (uZ⁻¹).val.val) huZ_val.symm
    change t • (rZ * 1 * (uZ⁻¹).val.val) = bZc
    calc
      t • (rZ * 1 * (uZ⁻¹).val.val)
          = algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ) t *
              (rZ * 1 * (uZ⁻¹).val.val) := by
              exact Algebra.smul_def t (rZ * 1 * (uZ⁻¹).val.val)
      _ = algebraMap A (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ) t *
              (rZ * (uZ⁻¹).val.val) := by rw [mul_one]
      _ = ePos.val.val * (rZ * (uZ⁻¹).val.val) := by
              rw [hlamZ]
              exact congrArg (fun y => y * (rZ * (uZ⁻¹).val.val)) hPos.symm
      _ = ePos.val.val * ((eNeg.val.val * bZc) * (uZ⁻¹).val.val) := by
              rw [hrZ_eq]
      _ = (uZ.val.val * bZc) * (uZ⁻¹).val.val := hrearr
      _ = bZc := by
              have hc := hcenter_cancel uZ bZc uZ.val.val rfl
              simpa [mul_one] using hc
  have hZterm : t * masterComponentIntegralZ X I
        (rZ * 1 * (((seidelNormalFactorZNegUnit X.over I r hr hcodim g 0) *
          (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0))⁻¹).val.val) =
      masterComponentIntegralZ X I bZc := by
    rw [← smul_eq_mul, ← (masterComponentIntegralZ X I).map_smul]
    have hZring' : t • (rZ * 1 * (((seidelNormalFactorZNegUnit X.over I r hr hcodim g 0) *
        (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0))⁻¹).val.val) = bZc := by
      change t • (rZ * 1 * (uZ⁻¹).val.val) = bZc
      exact hZring
    rw [hZring']
  have hrXt_eq : rXt = 0 := by
    dsimp only [rXt]
    rw [hXt_zero, Polynomial.C_0, map_zero]
  have hXtterm : t * masterComponentIntegralXt X I
        (rXt * 1 * ((seidelNormalFactorXtUnit X.over I r hr hcodim g 0)⁻¹).val.val) = 0 := by
    rw [hrXt_eq]
    simp
  rw [mul_add, mul_add, hXterm, hZterm, hXtterm, add_zero, sub_eq_add_neg]
  exact add_comm _ _

end HodgeAtoms
