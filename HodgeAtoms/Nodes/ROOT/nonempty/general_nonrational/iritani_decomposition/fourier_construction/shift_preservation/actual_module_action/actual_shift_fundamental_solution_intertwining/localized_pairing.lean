module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.normal_factor_units

import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorZPos.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import Hironaka.Scheme.BlowUpSequence.SmoothCenter
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "A" => HomogeneousParameterLocalization ℂ
local notation "Zc[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterEquivariantTarget X I
local notation "F[" X "," I "]" => ComplexPoint (W[X, I]).over
local notation "L[" X "," I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ

section FixedIntegrals

/-- Localized complex Borel integration on the `X`-fixed component of the master blowup, using its
canonical complex manifold orientation. -/
def masterComponentIntegralX (X : SmoothProjectiveComplexVariety) :
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ →ₗ[A] A :=
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let nX := TopologicalSpace.dim X.scheme
  letI : SmoothOfRelativeDimension nX X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : ChartedSpace (Fin (2 * nX) → ℝ) (ComplexPoint X.over) :=
    complexChartRealCharts nX (ComplexPoint X.over)
  localizedComplexBorelIntegral (ComplexPoint X.over) (2 * nX)
    (complexChartTauOrientationData nX (ComplexPoint X.over)) (fun _ _ => rfl)

/-- Localized complex Borel integration on the `Z`-fixed component of the master blowup, using its
canonical complex manifold orientation. -/
def masterComponentIntegralZ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] :
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ →ₗ[A] A :=
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  let nZ := TopologicalSpace.dim I.subscheme
  letI : SmoothOfRelativeDimension nZ Zc[X.over, I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  letI : IsProjective Zc[X.over, I].hom := by
    obtain ⟨P⟩ := (inferInstance : IsProjective X.over.hom).nonempty_presentation
    have := P.isClosedImmersion
    exact ⟨⟨{ ambientDimension := P.ambientDimension
              immersion := I.subschemeι ≫ P.immersion
              immersion_toBase := by rw [Category.assoc, P.immersion_toBase]; rfl }⟩⟩
  letI : ChartedSpace (Fin (2 * nZ) → ℝ) (ComplexPoint Zc[X.over, I]) :=
    complexChartRealCharts nZ (ComplexPoint Zc[X.over, I])
  localizedComplexBorelIntegral (ComplexPoint Zc[X.over, I]) (2 * nZ)
    (complexChartTauOrientationData nZ (ComplexPoint Zc[X.over, I])) (fun _ _ => rfl)

/-- Localized complex Borel integration on the strict-transform `X̃`-fixed component of the master
blowup, using its canonical complex manifold orientation. -/
def masterComponentIntegralXt (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [Smooth (I.subschemeι ≫ X.over.hom)] :
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ →ₗ[A] A :=
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  let nX := TopologicalSpace.dim X.scheme
  letI : SmoothOfRelativeDimension nX X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : SmoothOfRelativeDimension nX Blc[X.over, I].hom :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom nX I
  letI : IsProjective Blc[X.over, I].hom := (blowup_projectivity (X := X.over) I).2
  letI : ChartedSpace (Fin (2 * nX) → ℝ) (ComplexPoint Blc[X.over, I]) :=
    complexChartRealCharts nX (ComplexPoint Blc[X.over, I])
  localizedComplexBorelIntegral (ComplexPoint Blc[X.over, I]) (2 * nX)
    (complexChartTauOrientationData nX (ComplexPoint Blc[X.over, I])) (fun _ _ => rfl)

/-- Translation equivariance of `masterComponentIntegralX` (step 2c on `X`). -/
theorem masterComponentIntegralX_translate (X : SmoothProjectiveComplexVariety) (k : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    ∀ u : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ,
      masterComponentIntegralX X (localizedBorelTranslate (ComplexPoint X.over) (fun _ _ => rfl) k u) =
        homogeneousParameterTranslationAlgEquiv ℂ k (masterComponentIntegralX X u) := by
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let nX := TopologicalSpace.dim X.scheme
  letI : SmoothOfRelativeDimension nX X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : ChartedSpace (Fin (2 * nX) → ℝ) (ComplexPoint X.over) :=
    complexChartRealCharts nX (ComplexPoint X.over)
  intro u
  exact localizedComplexBorelIntegral_translate (ComplexPoint X.over) (2 * nX)
    (complexChartTauOrientationData nX (ComplexPoint X.over)) (fun _ _ => rfl) k u

/-- Translation equivariance of `masterComponentIntegralZ` (step 2c on `Z`). -/
theorem masterComponentIntegralZ_translate (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (k : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    ∀ u : LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ,
      masterComponentIntegralZ X I
          (localizedBorelTranslate (ComplexPoint Zc[X.over, I]) (fun _ _ => rfl) k u) =
        homogeneousParameterTranslationAlgEquiv ℂ k (masterComponentIntegralZ X I u) := by
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  let nZ := TopologicalSpace.dim I.subscheme
  letI : SmoothOfRelativeDimension nZ Zc[X.over, I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  letI : IsProjective Zc[X.over, I].hom := by
    obtain ⟨P⟩ := (inferInstance : IsProjective X.over.hom).nonempty_presentation
    have := P.isClosedImmersion
    exact ⟨⟨{ ambientDimension := P.ambientDimension
              immersion := I.subschemeι ≫ P.immersion
              immersion_toBase := by rw [Category.assoc, P.immersion_toBase]; rfl }⟩⟩
  letI : ChartedSpace (Fin (2 * nZ) → ℝ) (ComplexPoint Zc[X.over, I]) :=
    complexChartRealCharts nZ (ComplexPoint Zc[X.over, I])
  intro u
  exact localizedComplexBorelIntegral_translate (ComplexPoint Zc[X.over, I]) (2 * nZ)
    (complexChartTauOrientationData nZ (ComplexPoint Zc[X.over, I])) (fun _ _ => rfl) k u

/-- Translation equivariance of `masterComponentIntegralXt` (step 2c on `X̃`). -/
theorem masterComponentIntegralXt_translate (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData) [Smooth (I.subschemeι ≫ X.over.hom)] (k : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ u : LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ,
      masterComponentIntegralXt X I
          (localizedBorelTranslate (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) k u) =
        homogeneousParameterTranslationAlgEquiv ℂ k (masterComponentIntegralXt X I u) := by
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  let nX := TopologicalSpace.dim X.scheme
  letI : SmoothOfRelativeDimension nX X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : SmoothOfRelativeDimension nX Blc[X.over, I].hom :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom nX I
  letI : IsProjective Blc[X.over, I].hom := (blowup_projectivity (X := X.over) I).2
  letI : ChartedSpace (Fin (2 * nX) → ℝ) (ComplexPoint Blc[X.over, I]) :=
    complexChartRealCharts nX (ComplexPoint Blc[X.over, I])
  intro u
  exact localizedComplexBorelIntegral_translate (ComplexPoint Blc[X.over, I]) (2 * nX)
    (complexChartTauOrientationData nX (ComplexPoint Blc[X.over, I])) (fun _ _ => rfl) k u

/-- Parity invariance of `masterComponentIntegralX`. -/
theorem masterComponentIntegralX_parity (X : SmoothProjectiveComplexVariety) :
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    ∀ u : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ,
      masterComponentIntegralX X (localizedBorelLoopParity (ComplexPoint X.over) u) =
        masterComponentIntegralX X u := by
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let nX := TopologicalSpace.dim X.scheme
  letI : SmoothOfRelativeDimension nX X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : ChartedSpace (Fin (2 * nX) → ℝ) (ComplexPoint X.over) :=
    complexChartRealCharts nX (ComplexPoint X.over)
  intro u
  exact localizedComplexBorelIntegral_parity_of_even (ComplexPoint X.over) (2 * nX)
    (complexChartTauOrientationData nX (ComplexPoint X.over)) (fun _ _ => rfl) (even_two_mul nX) u

/-- Parity invariance of `masterComponentIntegralZ`. -/
theorem masterComponentIntegralZ_parity (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] :
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    ∀ u : LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ,
      masterComponentIntegralZ X I (localizedBorelLoopParity (ComplexPoint Zc[X.over, I]) u) =
        masterComponentIntegralZ X I u := by
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  let nZ := TopologicalSpace.dim I.subscheme
  letI : SmoothOfRelativeDimension nZ Zc[X.over, I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  letI : IsProjective Zc[X.over, I].hom := by
    obtain ⟨P⟩ := (inferInstance : IsProjective X.over.hom).nonempty_presentation
    have := P.isClosedImmersion
    exact ⟨⟨{ ambientDimension := P.ambientDimension
              immersion := I.subschemeι ≫ P.immersion
              immersion_toBase := by rw [Category.assoc, P.immersion_toBase]; rfl }⟩⟩
  letI : ChartedSpace (Fin (2 * nZ) → ℝ) (ComplexPoint Zc[X.over, I]) :=
    complexChartRealCharts nZ (ComplexPoint Zc[X.over, I])
  intro u
  exact localizedComplexBorelIntegral_parity_of_even (ComplexPoint Zc[X.over, I]) (2 * nZ)
    (complexChartTauOrientationData nZ (ComplexPoint Zc[X.over, I])) (fun _ _ => rfl)
    (even_two_mul nZ) u

/-- Parity invariance of `masterComponentIntegralXt`. -/
theorem masterComponentIntegralXt_parity (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData) [Smooth (I.subschemeι ≫ X.over.hom)] :
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ u : LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ,
      masterComponentIntegralXt X I (localizedBorelLoopParity (ComplexPoint Blc[X.over, I]) u) =
        masterComponentIntegralXt X I u := by
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  let nX := TopologicalSpace.dim X.scheme
  letI : SmoothOfRelativeDimension nX X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : SmoothOfRelativeDimension nX Blc[X.over, I].hom :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom nX I
  letI : IsProjective Blc[X.over, I].hom := (blowup_projectivity (X := X.over) I).2
  letI : ChartedSpace (Fin (2 * nX) → ℝ) (ComplexPoint Blc[X.over, I]) :=
    complexChartRealCharts nX (ComplexPoint Blc[X.over, I])
  intro u
  exact localizedComplexBorelIntegral_parity_of_even (ComplexPoint Blc[X.over, I]) (2 * nX)
    (complexChartTauOrientationData nX (ComplexPoint Blc[X.over, I])) (fun _ _ => rfl)
    (even_two_mul nX) u

/-- Nondegeneracy of `masterComponentIntegralX`. -/
theorem masterComponentIntegralX_nondegenerate (X : SmoothProjectiveComplexVariety) :
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint X.over)
    ∀ u : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ,
      (∀ v, masterComponentIntegralX X (u * v) = 0) → u = 0 := by
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint X.over)
  let nX := TopologicalSpace.dim X.scheme
  letI : SmoothOfRelativeDimension nX X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : ChartedSpace (Fin (2 * nX) → ℝ) (ComplexPoint X.over) :=
    complexChartRealCharts nX (ComplexPoint X.over)
  intro u hu
  exact localizedComplexBorelIntegral_nondegenerate (ComplexPoint X.over) (2 * nX)
    (complexChartTauOrientationData nX (ComplexPoint X.over)) (fun _ _ => rfl) u hu

/-- Nondegeneracy of `masterComponentIntegralZ`. -/
theorem masterComponentIntegralZ_nondegenerate (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] :
    letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
    ∀ u : LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ,
      (∀ v, masterComponentIntegralZ X I (u * v) = 0) → u = 0 := by
  letI : MulAction ℂˣ (ComplexPoint Zc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Zc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Zc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Zc[X.over, I])
  let nZ := TopologicalSpace.dim I.subscheme
  letI : SmoothOfRelativeDimension nZ Zc[X.over, I].hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  letI : IsProjective Zc[X.over, I].hom := by
    obtain ⟨P⟩ := (inferInstance : IsProjective X.over.hom).nonempty_presentation
    have := P.isClosedImmersion
    exact ⟨⟨{ ambientDimension := P.ambientDimension
              immersion := I.subschemeι ≫ P.immersion
              immersion_toBase := by rw [Category.assoc, P.immersion_toBase]; rfl }⟩⟩
  letI : ChartedSpace (Fin (2 * nZ) → ℝ) (ComplexPoint Zc[X.over, I]) :=
    complexChartRealCharts nZ (ComplexPoint Zc[X.over, I])
  intro u hu
  exact localizedComplexBorelIntegral_nondegenerate (ComplexPoint Zc[X.over, I]) (2 * nZ)
    (complexChartTauOrientationData nZ (ComplexPoint Zc[X.over, I])) (fun _ _ => rfl) u hu

/-- Nondegeneracy of `masterComponentIntegralXt`. -/
theorem masterComponentIntegralXt_nondegenerate (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData) [Smooth (I.subschemeι ≫ X.over.hom)] :
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    ∀ u : LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ,
      (∀ v, masterComponentIntegralXt X I (u * v) = 0) → u = 0 := by
  letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
    trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
  let nX := TopologicalSpace.dim X.scheme
  letI : SmoothOfRelativeDimension nX X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : SmoothOfRelativeDimension nX Blc[X.over, I].hom :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom nX I
  letI : IsProjective Blc[X.over, I].hom := (blowup_projectivity (X := X.over) I).2
  letI : ChartedSpace (Fin (2 * nX) → ℝ) (ComplexPoint Blc[X.over, I]) :=
    complexChartRealCharts nX (ComplexPoint Blc[X.over, I])
  intro u hu
  exact localizedComplexBorelIntegral_nondegenerate (ComplexPoint Blc[X.over, I]) (2 * nX)
    (complexChartTauOrientationData nX (ComplexPoint Blc[X.over, I])) (fun _ _ => rfl) u hu

end FixedIntegrals

section MasterPairing

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The Atiyah–Bott localized equivariant Poincaré pairing `Q : L →ₗ[A] L →ₗ[A] A` on the
localized Borel loop cohomology of the master blowup `W`: the sum over the three fixed components
`X`, `Z`, `X̃` of `∫_{F_j} res(u)_j * res(v)_j * e_j⁻¹`. -/
def masterLocalizedPairing :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    L[X, I] →ₗ[A] L[X, I] →ₗ[A] A :=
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
  let res := masterBorelRestrictionHom X.over I g
  let eXInv : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ :=
    ((seidelNormalFactorXUnit X.over I r hr hcodim g 0)⁻¹).val.val
  let eZInv : LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ :=
    (((seidelNormalFactorZNegUnit X.over I r hr hcodim g 0) *
      (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0))⁻¹).val.val
  let eXtInv : LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ :=
    ((seidelNormalFactorXtUnit X.over I r hr hcodim g 0)⁻¹).val.val
  have hcomp_add_left : ∀ {R : Type} [Ring R] [Algebra A R]
      (INT : R →ₗ[A] A) (u₁ u₂ v e : R),
      INT ((u₁ + u₂) * v * e) = INT (u₁ * v * e) + INT (u₂ * v * e) := by
    intro R _ _ INT u₁ u₂ v e
    rw [add_mul, add_mul, INT.map_add]
  have hcomp_smul_left : ∀ {R : Type} [Ring R] [Algebra A R]
      (INT : R →ₗ[A] A) (a : A) (u v e : R),
      INT ((a • u) * v * e) = a • INT (u * v * e) := by
    intro R _ _ INT a u v e
    rw [smul_mul_assoc, smul_mul_assoc, INT.map_smul]
  have hcomp_add_right : ∀ {R : Type} [Ring R] [Algebra A R]
      (INT : R →ₗ[A] A) (u v₁ v₂ e : R),
      INT (u * (v₁ + v₂) * e) = INT (u * v₁ * e) + INT (u * v₂ * e) := by
    intro R _ _ INT u v₁ v₂ e
    rw [mul_add, add_mul, INT.map_add]
  have hcomp_smul_right : ∀ {R : Type} [Ring R] [Algebra A R]
      (INT : R →ₗ[A] A) (a : A) (u v e : R),
      INT (u * (a • v) * e) = a • INT (u * v * e) := by
    intro R _ _ INT a u v e
    rw [mul_smul_comm, smul_mul_assoc, INT.map_smul]
  LinearMap.mk₂ A
    (fun u v =>
      masterComponentIntegralX X ((res u).1 * (res v).1 * eXInv) +
      masterComponentIntegralZ X I ((res u).2.1 * (res v).2.1 * eZInv) +
      masterComponentIntegralXt X I ((res u).2.2 * (res v).2.2 * eXtInv))
    (fun u₁ u₂ v => by
      have hres : res (u₁ + u₂) = res u₁ + res u₂ := res.map_add u₁ u₂
      rw [hres]
      change masterComponentIntegralX X (((res u₁).1 + (res u₂).1) * (res v).1 * eXInv) +
          masterComponentIntegralZ X I (((res u₁).2.1 + (res u₂).2.1) * (res v).2.1 * eZInv) +
          masterComponentIntegralXt X I (((res u₁).2.2 + (res u₂).2.2) * (res v).2.2 * eXtInv) = _
      rw [hcomp_add_left, hcomp_add_left, hcomp_add_left]
      abel)
    (fun a u v => by
      have hres : res (a • u) = a • res u := res.toLinearMap.map_smul a u
      rw [hres]
      change masterComponentIntegralX X ((a • (res u).1) * (res v).1 * eXInv) +
          masterComponentIntegralZ X I ((a • (res u).2.1) * (res v).2.1 * eZInv) +
          masterComponentIntegralXt X I ((a • (res u).2.2) * (res v).2.2 * eXtInv) = _
      rw [hcomp_smul_left, hcomp_smul_left, hcomp_smul_left, smul_add, smul_add])
    (fun u v₁ v₂ => by
      have hres : res (v₁ + v₂) = res v₁ + res v₂ := res.map_add v₁ v₂
      rw [hres]
      change masterComponentIntegralX X ((res u).1 * ((res v₁).1 + (res v₂).1) * eXInv) +
          masterComponentIntegralZ X I ((res u).2.1 * ((res v₁).2.1 + (res v₂).2.1) * eZInv) +
          masterComponentIntegralXt X I ((res u).2.2 * ((res v₁).2.2 + (res v₂).2.2) * eXtInv) = _
      rw [hcomp_add_right, hcomp_add_right, hcomp_add_right]
      abel)
    (fun a u v => by
      have hres : res (a • v) = a • res v := res.toLinearMap.map_smul a v
      rw [hres]
      change masterComponentIntegralX X ((res u).1 * (a • (res v).1) * eXInv) +
          masterComponentIntegralZ X I ((res u).2.1 * (a • (res v).2.1) * eZInv) +
          masterComponentIntegralXt X I ((res u).2.2 * (a • (res v).2.2) * eXtInv) = _
      rw [hcomp_smul_right, hcomp_smul_right, hcomp_smul_right, smul_add, smul_add])

/-- Unfolding formula for `masterLocalizedPairing`. -/
theorem masterLocalizedPairing_apply :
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
    ∀ u v : L[X, I],
      masterLocalizedPairing X I r hr hcodim g u v =
        masterComponentIntegralX X
          ((masterBorelRestrictionHom X.over I g u).1 *
            (masterBorelRestrictionHom X.over I g v).1 *
            ((seidelNormalFactorXUnit X.over I r hr hcodim g 0)⁻¹).val.val) +
        masterComponentIntegralZ X I
          ((masterBorelRestrictionHom X.over I g u).2.1 *
            (masterBorelRestrictionHom X.over I g v).2.1 *
            (((seidelNormalFactorZNegUnit X.over I r hr hcodim g 0) *
              (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0))⁻¹).val.val) +
        masterComponentIntegralXt X I
          ((masterBorelRestrictionHom X.over I g u).2.2 *
            (masterBorelRestrictionHom X.over I g v).2.2 *
            ((seidelNormalFactorXtUnit X.over I r hr hcodim g 0)⁻¹).val.val) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  intro u v
  rfl

/-- Parity self-adjointness of `masterLocalizedPairing` (step 2a):
`Q (par u) v = Q u (par v)`. -/
theorem masterLocalizedPairing_parity :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ u v : L[X, I],
      masterLocalizedPairing X I r hr hcodim g (localizedBorelLoopParity F[X, I] u) v =
        masterLocalizedPairing X I r hr hcodim g u (localizedBorelLoopParity F[X, I] v) := by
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
  have hinv_par : ∀ {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
      (u : (Subring.center (LocalizedBorelLoopCohomology F ℂ))ˣ),
      localizedBorelLoopParity F u.val.val = u.val.val →
      localizedBorelLoopParity F (u⁻¹).val.val = (u⁻¹).val.val := by
    intro F _ _ _ u hu
    have h1 : (u⁻¹).val.val * u.val.val = 1 := by
      have h : (u⁻¹ * u).val.val = 1 := by rw [inv_mul_cancel]; rfl
      rw [Units.val_mul, Subring.coe_mul] at h
      exact h
    have h2 : u.val.val * (u⁻¹).val.val = 1 := by
      have h : (u * u⁻¹).val.val = 1 := by rw [mul_inv_cancel]; rfl
      rw [Units.val_mul, Subring.coe_mul] at h
      exact h
    have h3 := congrArg (localizedBorelLoopParity F) h1
    rw [map_mul, map_one, hu] at h3
    calc localizedBorelLoopParity F (u⁻¹).val.val
        = localizedBorelLoopParity F (u⁻¹).val.val * (u.val.val * (u⁻¹).val.val) := by
            rw [h2, mul_one]
      _ = (localizedBorelLoopParity F (u⁻¹).val.val * u.val.val) * (u⁻¹).val.val := by
            rw [mul_assoc]
      _ = 1 * (u⁻¹).val.val := by rw [h3]
      _ = (u⁻¹).val.val := one_mul _
  have heX_par :
      localizedBorelLoopParity (ComplexPoint X.over)
        ((seidelNormalFactorXUnit X.over I r hr hcodim g 0)⁻¹).val.val =
      ((seidelNormalFactorXUnit X.over I r hr hcodim g 0)⁻¹).val.val := by
    apply hinv_par
    have hval : (seidelNormalFactorXUnit X.over I r hr hcodim g 0).val.val =
        masterNormalFactorX X.over 0 := by
      rw [seidelNormalFactorXUnit_def]
      exact congrArg (fun z : Subring.center (LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ) =>
        (z : LocalizedBorelLoopCohomology (ComplexPoint X.over) ℂ))
        (IsUnit.unit_spec (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g 0).1.choose_spec)
    rw [hval]
    have hmem := masterNormalFactorX_mem_degree X.over 0
    rw [localizedBorelLoopParity_of_mem_degree (ComplexPoint X.over) 2 _ hmem]
    simp
  have heZ_par :
      localizedBorelLoopParity (ComplexPoint Zc[X.over, I])
        (((seidelNormalFactorZNegUnit X.over I r hr hcodim g 0) *
          (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0))⁻¹).val.val =
      (((seidelNormalFactorZNegUnit X.over I r hr hcodim g 0) *
        (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0))⁻¹).val.val := by
    apply hinv_par
    rw [Units.val_mul, Subring.coe_mul, map_mul]
    have hZPos : localizedBorelLoopParity (ComplexPoint Zc[X.over, I])
        (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0).val.val =
        (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0).val.val := by
      have hval : (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0).val.val =
          masterNormalFactorZPos X.over I 0 := by
        rw [seidelNormalFactorZPosUnit_def]
        exact congrArg
          (fun z : Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ) =>
            (z : LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ))
          (IsUnit.unit_spec
            (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g 0).2.2.1.choose_spec)
      rw [hval]
      have hmem := masterNormalFactorZPos_mem_degree X.over I 0
      rw [localizedBorelLoopParity_of_mem_degree (ComplexPoint Zc[X.over, I]) 2 _ hmem]
      simp
    have hZNeg : localizedBorelLoopParity (ComplexPoint Zc[X.over, I])
        (seidelNormalFactorZNegUnit X.over I r hr hcodim g 0).val.val =
        (seidelNormalFactorZNegUnit X.over I r hr hcodim g 0).val.val := by
      letI : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) Zc[X.over, I].hom :=
        SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
      let i : Zc[X.over, I] ⟶ X.over := Over.homMk I.subschemeι rfl
      have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion I.subschemeι)
      let emb : TauCeti.SmoothEmbedding
          𝓘(ℂ, Fin (TopologicalSpace.dim I.subscheme) → ℂ)
          𝓘(ℂ, Fin (TopologicalSpace.dim X.over.left) → ℂ) ω
          (ComplexPoint Zc[X.over, I]) (ComplexPoint X.over) :=
        TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (Point.map i)
          (closedImmersion_complexPoint_isSmoothEmbedding i
            (TopologicalSpace.dim X.over.left) (TopologicalSpace.dim I.subscheme))
      have hdim : Module.finrank ℂ (Fin r → ℂ) =
          Module.finrank ℂ (Fin (TopologicalSpace.dim X.over.left) → ℂ) -
          Module.finrank ℂ (Fin (TopologicalSpace.dim I.subscheme) → ℂ) := by
        have : JacobsonSpace I.subscheme :=
          LocallyOfFiniteType.jacobsonSpace (I.subschemeι ≫ X.over.hom)
        have hcl : closure (closedPoints I.subscheme) = Set.univ := by
          simpa using JacobsonSpace.closure_inter_closedPoints (X := I.subscheme) isClosed_univ
        obtain ⟨z, hz⟩ : (closedPoints I.subscheme).Nonempty := by
          rw [← closure_nonempty_iff, hcl]
          exact Set.univ_nonempty
        have hzX : IsClosed ({I.subschemeι z} : Set X.over.left) := by
          simpa [Set.image_singleton] using I.subschemeι.isClosedEmbedding.isClosedMap _ hz
        obtain ⟨m, hmZ, hmX⟩ := hcodim z
        have hZ : Order.coheight z = TopologicalSpace.dim I.subscheme :=
          SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
            (f := I.subschemeι ≫ X.over.hom) z hz
        have hX : Order.coheight (I.subschemeι z) = TopologicalSpace.dim X.over.left :=
          SmoothOfRelativeDimension.coheight_eq_dimension_of_isClosed
            (f := X.over.hom) (I.subschemeι z) hzX
        have hmZ' : m = TopologicalSpace.dim I.subscheme := Nat.cast_injective (hmZ.trans hZ)
        have hmX' : m + r = TopologicalSpace.dim X.over.left := Nat.cast_injective (hmX.trans hX)
        simp only [Module.finrank_fin_fun]
        omega
      letI : FiberBundle (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
        emb.normalSpaceFiberBundle WithTop.top_ne_zero hdim
      letI : VectorBundle ℂ (Fin r → ℂ) (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) :=
        emb.normalSpaceVectorBundle WithTop.top_ne_zero hdim
      let ch : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint Zc[X.over, I]) ℂ :=
        fun k => masterNormalChernClass (ComplexPoint Zc[X.over, I]) (Fin r → ℂ)
          (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) ℂ
          (k.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
      have hval : (seidelNormalFactorZNegUnit X.over I r hr hcodim g 0).val.val =
          masterNormalFactorZNeg (ComplexPoint Zc[X.over, I]) r ch 0 := by
        rw [seidelNormalFactorZNegUnit_def]
        exact congrArg
          (fun z : Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ) =>
            (z : LocalizedBorelLoopCohomology (ComplexPoint Zc[X.over, I]) ℂ))
          (IsUnit.unit_spec
            (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g 0).2.1.choose_spec)
      rw [hval]
      have hch : ∀ k : Fin (r + 1), ∃ α : (TopCat.of (ComplexPoint Zc[X.over, I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * k.1),
          ch k = DirectSum.of (fun d : ℕ => ((TopCat.of (ComplexPoint Zc[X.over, I])).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type)) (2 * k.1) α := fun k =>
        (masterNormalChernClass_spec (ComplexPoint Zc[X.over, I]) (Fin r → ℂ)
          (fun z => emb.isImmersion.NormalSpace z WithTop.top_ne_zero) ℂ).2.1
          (k.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))
      have hmem := masterNormalFactorZNeg_mem_degree (ComplexPoint Zc[X.over, I]) r ch hch 0
      rw [localizedBorelLoopParity_of_mem_degree (ComplexPoint Zc[X.over, I]) (2 * (r : ℤ)) _ hmem]
      simp
    rw [hZNeg, hZPos]
  have heXt_par :
      localizedBorelLoopParity (ComplexPoint Blc[X.over, I])
        ((seidelNormalFactorXtUnit X.over I r hr hcodim g 0)⁻¹).val.val =
      ((seidelNormalFactorXtUnit X.over I r hr hcodim g 0)⁻¹).val.val := by
    apply hinv_par
    have hval : (seidelNormalFactorXtUnit X.over I r hr hcodim g 0).val.val =
        masterNormalFactorXt X.over I g 0 := by
      rw [seidelNormalFactorXtUnit_def]
      exact congrArg
        (fun z : Subring.center (LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ) =>
          (z : LocalizedBorelLoopCohomology (ComplexPoint Blc[X.over, I]) ℂ))
        (IsUnit.unit_spec
          (masterNormalFactors_central_and_isUnit X.over I r hr hcodim g 0).2.2.2.choose_spec)
    rw [hval]
    have hmem := masterNormalFactorXt_mem_degree X.over I g 0
    rw [localizedBorelLoopParity_of_mem_degree (ComplexPoint Blc[X.over, I]) 2 _ hmem]
    simp
  have hcomp_par : ∀ {R : Type} [Ring R] [Algebra A R]
      (INT : R →ₗ[A] A) (par : R ≃ₐ[A] R)
      (hINT : ∀ x, INT (par x) = INT x) (hinvol : ∀ x, par (par x) = x)
      (a b e : R) (he : par e = e),
      INT (par a * b * e) = INT (a * par b * e) := by
    intro R _ _ INT par hINT hinvol a b e he
    rw [← hINT (par a * b * e), map_mul par, map_mul par, hinvol a, he]
  intro u v
  rw [masterLocalizedPairing_apply, masterLocalizedPairing_apply]
  have hres_par : ∀ w : L[X, I],
      (masterBorelRestrictionHom X.over I g (localizedBorelLoopParity F[X, I] w)).1 =
        localizedBorelLoopParity (ComplexPoint X.over) (masterBorelRestrictionHom X.over I g w).1 ∧
      (masterBorelRestrictionHom X.over I g (localizedBorelLoopParity F[X, I] w)).2.1 =
        localizedBorelLoopParity (ComplexPoint Zc[X.over, I])
          (masterBorelRestrictionHom X.over I g w).2.1 ∧
      (masterBorelRestrictionHom X.over I g (localizedBorelLoopParity F[X, I] w)).2.2 =
        localizedBorelLoopParity (ComplexPoint Blc[X.over, I])
          (masterBorelRestrictionHom X.over I g w).2.2 := by
    intro w
    have h1 := masterBorelRestrictionHom_apply X.over I g (localizedBorelLoopParity F[X, I] w)
    have h2 := masterBorelRestrictionHom_apply X.over I g w
    rw [h1, h2]
    refine ⟨?_, ?_, ?_⟩
    · exact (localizedBorelLoopParity_pullback _ _ _ w).symm
    · exact (localizedBorelLoopParity_pullback _ _ _ w).symm
    · exact (localizedBorelLoopParity_pullback _ _ _ w).symm
  rw [(hres_par u).1, (hres_par u).2.1, (hres_par u).2.2,
    (hres_par v).1, (hres_par v).2.1, (hres_par v).2.2]
  have hX := hcomp_par (masterComponentIntegralX X)
    (localizedBorelLoopParity (ComplexPoint X.over))
    (masterComponentIntegralX_parity X)
    (localizedBorelLoopParity_invol (ComplexPoint X.over))
    (masterBorelRestrictionHom X.over I g u).1
    (masterBorelRestrictionHom X.over I g v).1
    ((seidelNormalFactorXUnit X.over I r hr hcodim g 0)⁻¹).val.val heX_par
  have hZ := hcomp_par (masterComponentIntegralZ X I)
    (localizedBorelLoopParity (ComplexPoint Zc[X.over, I]))
    (masterComponentIntegralZ_parity X I)
    (localizedBorelLoopParity_invol (ComplexPoint Zc[X.over, I]))
    (masterBorelRestrictionHom X.over I g u).2.1
    (masterBorelRestrictionHom X.over I g v).2.1
    (((seidelNormalFactorZNegUnit X.over I r hr hcodim g 0) *
      (seidelNormalFactorZPosUnit X.over I r hr hcodim g 0))⁻¹).val.val heZ_par
  have hXt := hcomp_par (masterComponentIntegralXt X I)
    (localizedBorelLoopParity (ComplexPoint Blc[X.over, I]))
    (masterComponentIntegralXt_parity X I)
    (localizedBorelLoopParity_invol (ComplexPoint Blc[X.over, I]))
    (masterBorelRestrictionHom X.over I g u).2.2
    (masterBorelRestrictionHom X.over I g v).2.2
    ((seidelNormalFactorXtUnit X.over I r hr hcodim g 0)⁻¹).val.val heXt_par
  rw [hX, hZ, hXt]

/-- Nondegeneracy of `masterLocalizedPairing` against flipped polynomial test classes (step 2b):
if `Q u (flip (borelLoopToRational p)) = 0` for all `p : BorelLoopCohomologyRing F ℂ`, then
`u = 0`. -/
theorem masterLocalizedPairing_nondegenerate :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ u : L[X, I],
      (∀ p : BorelLoopCohomologyRing F[X, I] ℂ,
        masterLocalizedPairing X I r hr hcodim g u
          (localizedBorelLoopFlip F[X, I] (borelLoopToRational F[X, I] p)) = 0) →
      u = 0 := by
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
  intro u hu
  have hall : ∀ v : L[X, I], masterLocalizedPairing X I r hr hcodim g u v = 0 := by
    intro v
    have hflip : ∀ w : L[X, I],
        masterLocalizedPairing X I r hr hcodim g u (localizedBorelLoopFlip F[X, I] w) = 0 := by
      intro w
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ hw₁ hw₂ =>
        rw [map_add, map_add, hw₁, hw₂, add_zero]
      | tmul a p =>
        have htmul : a ⊗ₜ[MvPolynomial Bool ℂ] p = a • borelLoopToRational F[X, I] p := by
          rw [borelLoopToRational_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [htmul, localizedBorelLoopFlip_smul, map_smul, hu p, smul_zero]
    rw [← localizedBorelLoopFlip_invol F[X, I] v]
    exact hflip (localizedBorelLoopFlip F[X, I] v)
  let eRes := masterBorelRestrictionEquiv X.over I r hr hcodim g
  have hmul_inv : ∀ {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
      (c : (Subring.center (LocalizedBorelLoopCohomology F ℂ))ˣ),
      c.val.val * (c⁻¹).val.val = 1 := by
    intro F _ _ _ c
    have h : (c * c⁻¹).val.val = 1 := by rw [mul_inv_cancel]; rfl
    rw [Units.val_mul, Subring.coe_mul] at h
    exact h
  have hcancel : ∀ {R : Type} [Ring R] (x a e e' : R), e * e' = 1 →
      x * (a * e) * e' = x * a := by
    intro R _ x a e e' h
    rw [mul_assoc, mul_assoc, h, mul_one]
  have hX0 : (masterBorelRestrictionHom X.over I g u).1 = 0 := by
    apply masterComponentIntegralX_nondegenerate X
    intro a
    let eX := seidelNormalFactorXUnit X.over I r hr hcodim g 0
    let v : L[X, I] := eRes.symm (a * eX.val.val, 0, 0)
    have hv : masterBorelRestrictionHom X.over I g v = (a * eX.val.val, 0, 0) := by
      rw [← masterBorelRestrictionEquiv_apply X.over I r hr hcodim g v]
      exact eRes.apply_symm_apply _
    have h0 := hall v
    rw [masterLocalizedPairing_apply, hv] at h0
    simp only [mul_zero, zero_mul, map_zero, add_zero] at h0
    rw [hcancel _ a eX.val.val (eX⁻¹).val.val (hmul_inv eX)] at h0
    exact h0
  have hZ0 : (masterBorelRestrictionHom X.over I g u).2.1 = 0 := by
    apply masterComponentIntegralZ_nondegenerate X I
    intro a
    let eZ := seidelNormalFactorZNegUnit X.over I r hr hcodim g 0 *
      seidelNormalFactorZPosUnit X.over I r hr hcodim g 0
    let v : L[X, I] := eRes.symm (0, a * eZ.val.val, 0)
    have hv : masterBorelRestrictionHom X.over I g v = (0, a * eZ.val.val, 0) := by
      rw [← masterBorelRestrictionEquiv_apply X.over I r hr hcodim g v]
      exact eRes.apply_symm_apply _
    have h0 := hall v
    rw [masterLocalizedPairing_apply, hv] at h0
    simp only [mul_zero, zero_mul, map_zero, zero_add, add_zero] at h0
    rw [hcancel _ a eZ.val.val (eZ⁻¹).val.val (hmul_inv eZ)] at h0
    exact h0
  have hXt0 : (masterBorelRestrictionHom X.over I g u).2.2 = 0 := by
    apply masterComponentIntegralXt_nondegenerate X I
    intro a
    let eXt := seidelNormalFactorXtUnit X.over I r hr hcodim g 0
    let v : L[X, I] := eRes.symm (0, 0, a * eXt.val.val)
    have hv : masterBorelRestrictionHom X.over I g v = (0, 0, a * eXt.val.val) := by
      rw [← masterBorelRestrictionEquiv_apply X.over I r hr hcodim g v]
      exact eRes.apply_symm_apply _
    have h0 := hall v
    rw [masterLocalizedPairing_apply, hv] at h0
    simp only [mul_zero, zero_mul, map_zero, zero_add] at h0
    rw [hcancel _ a eXt.val.val (eXt⁻¹).val.val (hmul_inv eXt)] at h0
    exact h0
  apply (masterBorelRestrictionHom_bijective X.over I r hr hcodim g).injective
  have hzero : masterBorelRestrictionHom X.over I g 0 = 0 :=
    (masterBorelRestrictionHom X.over I g).map_zero
  exact (Prod.ext hX0 (Prod.ext hZ0 hXt0)).trans hzero.symm

end MasterPairing

end HodgeAtoms
