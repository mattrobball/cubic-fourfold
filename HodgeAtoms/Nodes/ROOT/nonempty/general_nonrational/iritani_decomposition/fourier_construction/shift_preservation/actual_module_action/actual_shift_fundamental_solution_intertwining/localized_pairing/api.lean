module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.complex_chart_tau_orientation
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Hironaka.Scheme.BlowUp.ExceptionalSetSmooth
import Hironaka.Scheme.BlowUpSequence.SmoothCenter

public noncomputable section
open AlgebraicGeometry CategoryTheory
namespace HodgeAtoms

/-- Express the X component integral in any supplied smooth dimension. -/
theorem masterComponentIntegralX_eq_localized (X : SmoothProjectiveComplexVariety)
    (d : ℕ) [SmoothOfRelativeDimension d X.over.hom] :
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    letI := complexChartRealCharts d (ComplexPoint X.over)
    masterComponentIntegralX X = localizedComplexBorelIntegral (ComplexPoint X.over) (2 * d)
      (complexChartTauOrientationData d (ComplexPoint X.over)) (fun _ _ => rfl) := by
  let : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  have h : d = TopologicalSpace.dim X.scheme :=
    SmoothOfRelativeDimension.eq_of_nonempty X.over.hom
  subst d
  rfl

/-- Express the Z component integral in any supplied smooth dimension. -/
theorem masterComponentIntegralZ_eq_localized (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (d : ℕ) [SmoothOfRelativeDimension d (Over.mk (I.subschemeι ≫ X.over.hom)).hom] [IsProjective (Over.mk (I.subschemeι ≫ X.over.hom)).hom] :
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    letI := complexChartRealCharts d (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))
    masterComponentIntegralZ X I = localizedComplexBorelIntegral (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) (2 * d)
      (complexChartTauOrientationData d (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) (fun _ _ => rfl) := by
  let : SmoothOfRelativeDimension (TopologicalSpace.dim I.subscheme) (Over.mk (I.subschemeι ≫ X.over.hom)).hom :=
    SmoothOfRelativeDimension.of_isIntegral (I.subschemeι ≫ X.over.hom)
  have : Nonempty (Over.mk (I.subschemeι ≫ X.over.hom)).left := inferInstanceAs (Nonempty I.subscheme)
  have h : d = TopologicalSpace.dim I.subscheme :=
    SmoothOfRelativeDimension.eq_of_nonempty (Over.mk (I.subschemeι ≫ X.over.hom)).hom
  subst d
  rfl

/-- Express the Xt component integral in any supplied smooth dimension. -/
theorem masterComponentIntegralXt_eq_localized (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [Nonempty I.blowUp] [Smooth (I.subschemeι ≫ X.over.hom)]
    (d : ℕ) [SmoothOfRelativeDimension d (Over.mk (I.blowUpπ ≫ X.over.hom)).hom] [IsProjective (Over.mk (I.blowUpπ ≫ X.over.hom)).hom] :
    letI : MulAction ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))))
    letI := trivialTorusAction_continuousSMul (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    letI := complexChartRealCharts d (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))
    masterComponentIntegralXt X I = localizedComplexBorelIntegral (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom))) (2 * d)
      (complexChartTauOrientationData d (ComplexPoint (Over.mk (I.blowUpπ ≫ X.over.hom)))) (fun _ _ => rfl) := by
  let : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  let : SmoothOfRelativeDimension (TopologicalSpace.dim X.scheme) (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom _ I
  have : Nonempty (Over.mk (I.blowUpπ ≫ X.over.hom)).left := inferInstanceAs (Nonempty I.blowUp)
  have h : d = TopologicalSpace.dim X.scheme :=
    SmoothOfRelativeDimension.eq_of_nonempty (Over.mk (I.blowUpπ ≫ X.over.hom)).hom
  subst d
  rfl

end HodgeAtoms
