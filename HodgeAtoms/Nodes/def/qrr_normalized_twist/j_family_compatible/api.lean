module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopTransition
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.transition.api
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.JIndex
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopTransition

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

variable (F : SmoothProjectiveComplexVariety)

/-- A compatible family of stage inputs with finitely supported J-terms gives a compatible
family of twisted J-function stages: the transition of the stage `n + 1` value is the stage
`n` value. -/
theorem jFamily_compatible (𝒜 : InvertibleSheaf F.over.left) {J : Type} [LinearOrder J]
    (pos : J → ℕ) (degx: J → ℤ)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (corr : ∀ m : ℕ, effectiveNumericalCurveClasses F.over.hom → (Fin m → CohomologyRing F) →
      (Fin m → ℕ) → Polynomial ℂ)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (t : ∀ n, LoopStage (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
      (CohomologyRing F) n)
    (ht : ∀ n, loopTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
      (CohomologyRing F) n (t (n + 1)) = t n)
    (hf : ∀ n, (JIndex (effectiveNumericalCurveClasses F.over.hom) I ∩
      Function.support (fun a => jTerm (novikovDegree F)
        (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos corr φ deg (dualVectors F φ)
        (twistCohomologyClass F hW V (-1)).natDegree
        (fun j => (twistCohomologyClass F hW V (-1)).coeff j) n (t n) a)).Finite)
    (n : ℕ) :
    loopTransition (energyOnEffectiveNumericalClasses F.over.hom 𝒜) degx pos
        (CohomologyRing F) n (jFamily F 𝒜 pos degx hW V corr φ deg t (n + 1)) =
      jFamily F 𝒜 pos degx hW V corr φ deg t n := by
  refine (loopTransition_jStage (novikovDegree F) (energyOnEffectiveNumericalClasses F.over.hom 𝒜)
    degx pos corr φ deg (dualVectors F φ) (twistCohomologyClass F hW V (-1)).natDegree
    (fun j => (twistCohomologyClass F hW V (-1)).coeff j) n (t (n + 1)) (hf (n + 1))).trans ?_
  rw [ht n]
  rfl

end HodgeAtoms.QRR
