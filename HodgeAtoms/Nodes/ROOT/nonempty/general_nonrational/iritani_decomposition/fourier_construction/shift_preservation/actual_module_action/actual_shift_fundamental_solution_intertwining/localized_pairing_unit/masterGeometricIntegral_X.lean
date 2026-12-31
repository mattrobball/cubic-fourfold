module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_constants

public import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.masterGeometricIntegral_X_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.masterGeometricIntegral_of_ordinary_top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_unit.api
import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin.api
import HodgeAtoms.Nodes.def.iritani.master_borel_support_gysin_lambda
import HodgeAtoms.Nodes.def.iritani.master_blowup_stable_map_target.dimensions
import HodgeAtoms.Nodes.def.iritani.ordinary_vanish_above_dimension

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

/-- The geometric pairing with the unit on a support Gysin class from the infinity fibre equals the localized integral on that component after substituting the torus parameter. -/
@[blueprint "HodgeAtoms.masterGeometricIntegral_X"]
theorem masterGeometricIntegral_X :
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
    ∀ c : BorelCohomologyRing (ComplexPoint X.over) ℂ,
      algebraMap P A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true)
          ((geometricBorelFundamentalSolutionRealization W[X, I]
            (masterTarget_action_coordinates g)).2.choose ((masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.1 c) 1)) =
        masterComponentIntegralX X
          (borelLoopToRational (ComplexPoint X.over) (Polynomial.C c)) := by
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
  let m := TopologicalSpace.dim X.scheme
  let D := ComplexPoint X.over
  let : SmoothOfRelativeDimension m X.over.hom :=
    SmoothOfRelativeDimension.of_isIntegral X.over.hom
  letI : ChartedSpace (Fin (2 * m) → ℝ) D := complexChartRealCharts m D
  let o := complexChartTauOrientationData m D
  refine masterGeometricIntegral_of_ordinary_top X I g D (fun _ _ => rfl) m
    (masterBlowup_dimensions X I r hr hcodim).1
    (ordinaryCohomologyRing_vanish_above_dimension X m)
    (masterComponentIntegralX X) (ordinaryComplexIntegral D (2 * m) o) ?_
    (fun hk a => ordinaryComplexIntegral_of_ne D (2 * m) o hk a)
    (masterBorelSupportGysin (R := ℂ) X.over I r hr hcodim g).2.1
    (masterBorelSupportGysin_mul_lambda X.over I r hr hcodim g).1
    (masterBorelSupportGysin_snd_fst_lof X.over I r hr hcodim g)
    (masterGeometricIntegral_X_top X I r hr hcodim g)
  intro x
  exact (masterComponentIntegralX_trivialAction X 1 x).trans (one_mul _)

end HodgeAtoms
