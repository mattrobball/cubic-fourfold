module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions

public section
open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
  (AmpleRealDivisorClass)

local notation "Base" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

attribute [local irreducible] Scheme.IdealSheafData.blowUp blowupCoefficientRings actualZBulkSeriesRing in
set_option cleanup.letToHave false in
/-- The second projection of `coefficientExtensions` is the chosen completed
Novikov bulk substitution for the blowup-side Kirwan curve-class map. -/
theorem coefficientExtensions_snd_eq
    (X : SmoothProjectiveComplexVariety)
    (I : X.over.left.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (ℓX : coefficientLatticeType X →+ ℝ)
    (hℓX : ∀ x ∈ coefficientConeX X I r hr hcodim g, x ≠ 0 → 0 < ℓX x)
    (hiX : coefficientInteriorDual (coefficientConeX X I r hr hcodim g) ℓX)
    (ℓXt : coefficientLatticeType X →+ ℝ)
    (hℓXt : ∀ x ∈ coefficientConeXt X I r hr hcodim g, x ≠ 0 → 0 < ℓXt x)
    (hiXt : coefficientInteriorDual (coefficientConeXt X I r hr hcodim g) ℓXt)
    (d : {a : ℕ // 0 < a} → ℕ)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (smoothCenterBlowupVariety X I r hr hcodim).scheme)
    (hAXt : IsAmple (smoothCenterBlowupVariety X I r hr hcodim).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
    (hdegreeX : ∀ i, d (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of
        (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
    (hdegreeXt : ∀ i, d (jXt i) = eXt i) :
  let Xt : SmoothProjectiveComplexVariety := smoothCenterBlowupVariety X I r hr hcodim
  letI : IsIntegral I.blowUp := Xt.isIntegral
  let Λ := coefficientLatticeType X
  let degree : Λ →+ ℤ := (coefficientCurveLattice X I r hr hcodim g).1.2.2.2
  let CX := coefficientConeX X I r hr hcodim g
  let CXt := coefficientConeXt X I r hr hcodim g
  let targets := blowupCoefficientRings ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d
  let η := coefficientExtensions X I r hr hcodim g ω
    ℓX hℓX hiX ℓXt hℓXt hiXt d AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
  let wXt := ℓXt.comp CXt.subtype
  let nonnegX (x : CX) : 0 ≤ (ℓX.comp CX.subtype) x := coefficientWeightNonneg hℓX x
  let nonnegXt (x : CXt) : 0 ≤ wXt x := coefficientWeightNonneg hℓXt x
  let data := kirwanBulkCoefficientData X I r hr hcodim g ω
    ℓX hℓX hiX ℓXt hℓXt hiXt d nonnegX nonnegXt
  let κXt := data.choose_spec.choose
  let facts := data.choose_spec.choose_spec
  let injXt := facts.2.1
  let degreeXt := facts.2.2.2.1
  let finiteXt := facts.2.2.2.2.2.1
  let rings := facts.2.2.2.2.2.2.1
  η.2 = (novikovBulkSubstitution_exists Xt AXt hAXt LXt φXt eXt hφXt hunitXt d
      jXt hjXt hdegreeXt CXt (degree.comp CXt.subtype) wXt nonnegXt κXt injXt finiteXt
      degreeXt targets.2.2.1 rings.2).exists.choose := by
  have h := coefficientExtensionsSpec_proof X I r hr hcodim g ω
    ℓX hℓX hiX ℓXt hℓXt hiXt d AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
  unfold coefficientExtensionsSpec at h
  exact h.1

end HodgeAtoms
