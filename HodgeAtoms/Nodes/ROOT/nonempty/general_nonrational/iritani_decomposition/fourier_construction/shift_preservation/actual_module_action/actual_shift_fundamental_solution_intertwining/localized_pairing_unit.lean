module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_constants
import HodgeAtoms.Nodes.def.iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.def.iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.leading.translate_rational

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.masterGeometricIntegral_Xt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.masterGeometricIntegral_X
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.masterGeometricIntegral_center
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.masterLocalizedPairing_masterBorelSupportGysin_snd_snd_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.fixed_component_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_gysin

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

/-- For the master blowup, pairing any constant Borel class with the unit by the localized fixed component formula gives the geometric realization pairing embedded by substituting the torus parameter. -/
@[blueprint "HodgeAtoms.masterLocalizedPairing_unit"]
theorem masterLocalizedPairing_unit :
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
    (∀ c : BorelCohomologyRing F[X, I] ℂ,
      masterLocalizedPairing X I r hr hcodim g
          (borelLoopToRational F[X, I] (Polynomial.C c))
          (borelLoopToRational F[X, I] (Polynomial.C 1)) =
        algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true)
          ((geometricBorelFundamentalSolutionRealization W[X, I]
            (masterTarget_action_coordinates g)).2.choose c 1))) := by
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
  let H := BorelCohomologyRing F[X, I] ℂ
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda F[X, I] ℂ)).toRingHom
  let B := (geometricBorelFundamentalSolutionRealization W[X, I]
    (masterTarget_action_coordinates g)).2.choose
  let v := borelLoopToRational F[X, I] (Polynomial.C 1)
  let J := masterLocalizedPairing X I r hr hcodim g
  let loc := fun a : H => J (borelLoopToRational F[X, I] (Polynomial.C a)) v
  let geo := fun a : H => algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true) (B a 1))
  let t := algebraMap P A (MvPolynomial.X true)
  have hadd (a b : H) (ha : loc a = geo a) (hb : loc b = geo b) :
      loc (a + b) = geo (a + b) := by
    unfold loc geo at *
    rw [map_add, map_add, map_add, LinearMap.add_apply, ha, hb,
      map_add, LinearMap.add_apply, map_add, map_add]
  have hloc (a : H) (N : ℕ) :
      loc (borelLambda F[X, I] ℂ ^ N * a) = t ^ N * loc a := by
    have ht : localizedLambda F[X, I] = algebraMap A L[X, I] t := by
      rw [localizedLambda_def]
      exact (IsScalarTower.algebraMap_apply P A L[X, I] (MvPolynomial.X true)).symm
    unfold loc
    rw [Polynomial.C_mul, Polynomial.C_pow, borelLoopToRational_mul, borelLoopToRational_pow,
      borelLoopToRational_C_lambda, ht, ← map_pow, ← Algebra.smul_def, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
  have hgeo (a : H) (N : ℕ) :
      geo (borelLambda F[X, I] ℂ ^ N * a) = t ^ N * geo a := by
    have he : borelLambda F[X, I] ℂ ^ N * a = (Polynomial.X ^ N : Polynomial ℂ) • a := by
      change _ = Polynomial.aeval (R := ℂ) (borelLambda F[X, I] ℂ) (Polynomial.X ^ N) * a
      rw [map_pow, Polynomial.aeval_X]
    unfold geo t
    rw [he, map_smul, LinearMap.smul_apply, smul_eq_mul, map_mul, map_pow,
      Polynomial.aeval_X, map_mul, map_pow]
  intro c
  change loc c = geo c
  obtain ⟨N, x, y, z, hc⟩ := masterBorelSupportGysin_spans X.over I r hr hcodim g c
  apply (isUnit_parameter_localization.pow N).mul_left_cancel
  change t ^ N * loc c = t ^ N * geo c
  change borelLambda F[X, I] ℂ ^ N * c = _ at hc
  rw [← hloc, ← hgeo, hc]
  obtain ⟨hx, hy⟩ := masterLocalizedPairing_masterBorelSupportGysin_one X I r hr hcodim g
  exact hadd _ _ (hadd _ _
    ((hx x).trans (masterGeometricIntegral_Xt X I r hr hcodim g x).symm)
    ((hy y).trans (masterGeometricIntegral_X X I r hr hcodim g y).symm))
    ((masterLocalizedPairing_masterBorelSupportGysin_snd_snd_one X I r hr hcodim g z).trans
      (masterGeometricIntegral_center X I r hr hcodim g z).symm)


end HodgeAtoms
