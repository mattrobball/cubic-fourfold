module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import Hironaka.Scheme.BlowUpSequence.SmoothCenter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "A" => HomogeneousParameterLocalization ℂ
local notation "Blc[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)

/-- Evaluation of `masterComponentIntegralXt` on a pure tensor in the trivial-action
Künneth presentation. -/
theorem masterComponentIntegralXt_trivialAction
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [Smooth (I.subschemeι ≫ X.over.hom)] (a : A)
    (x : OrdinaryCohomologyRing (ComplexPoint Blc[X.over, I]) ℂ) :
    letI : MulAction ℂˣ (ComplexPoint Blc[X.over, I]) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Blc[X.over, I]))
    letI : ContinuousSMul ℂˣ (ComplexPoint Blc[X.over, I]) :=
      trivialTorusAction_continuousSMul (ComplexPoint Blc[X.over, I])
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.over.hom :=
      SmoothOfRelativeDimension.of_isIntegral X.over.hom
    letI : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) Blc[X.over, I].hom :=
      smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom (TopologicalSpace.dim X.scheme) I
    letI : IsProjective Blc[X.over, I].hom := (blowup_projectivity (X := X.over) I).2
    letI : ChartedSpace (Fin (2 * TopologicalSpace.dim X.scheme) → ℝ)
        (ComplexPoint Blc[X.over, I]) :=
      complexChartRealCharts (TopologicalSpace.dim X.scheme) (ComplexPoint Blc[X.over, I])
    masterComponentIntegralXt X I
        (trivialActionLocalizedHom (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) (a ⊗ₜ[ℂ] x)) =
      a * algebraMap ℂ A
        (ordinaryComplexIntegral (ComplexPoint Blc[X.over, I]) (2 * TopologicalSpace.dim X.scheme)
          (complexChartTauOrientationData (TopologicalSpace.dim X.scheme)
            (ComplexPoint Blc[X.over, I])) x) := by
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
  change localizedComplexBorelIntegral (ComplexPoint Blc[X.over, I]) (2 * nX)
      (complexChartTauOrientationData nX (ComplexPoint Blc[X.over, I])) (fun _ _ => rfl)
      (trivialActionLocalizedHom (ComplexPoint Blc[X.over, I]) (fun _ _ => rfl) (a ⊗ₜ[ℂ] x)) = _
  exact localizedComplexBorelIntegral_trivialAction (ComplexPoint Blc[X.over, I]) (2 * nX)
    (complexChartTauOrientationData nX (ComplexPoint Blc[X.over, I])) (fun _ _ => rfl) a x

end HodgeAtoms
