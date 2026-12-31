module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.coefficient_extension_api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.extensions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical DirectSum TensorProduct MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.«def».proper_numerical_curve_pushforward
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice
attribute [local irreducible] coefficientExtensions

variable (X : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (hiX : ℓX ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (hiXt : ℓXt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

variable (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf
        (smoothCenterBlowupVariety X I r hr hcodim).scheme) (hAXt : IsAmple (smoothCenterBlowupVariety X I r hr hcodim).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint
          (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)

local notation "Ebulk" => coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
  AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
  LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt

local notation "Rings" => blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db

set_option cleanup.letToHave false in
/-- The blowup coefficient substitution of the coefficient extensions is the completed Novikov
bulk substitution along an injective curve-class map with known values, degrees and finite
weight sublevels. -/
theorem coefficientExtensions_snd_exists_substitution
    [IsProper I.blowUpπ] [IsProper (I.blowUpπ ≫ X.over.hom)]
    (nonneg : ∀ x : coefficientConeXt X I r hr hcodim g,
      0 ≤ (ℓXt.comp (coefficientConeXt X I r hr hcodim g).subtype) x) :
    ∃ (κ : effectiveNumericalCurveClasses (smoothCenterBlowupVariety X I r hr hcodim).over.hom →+
          coefficientConeXt X I r hr hcodim g)
      (hκ : Function.Injective κ)
      (hfinite : ∀ B : ℝ, {m | (ℓXt.comp (coefficientConeXt X I r hr hcodim g).subtype) (κ m) ≤ B}.Finite)
      (hdeg : ∀ m, (((coefficientCurveLattice X I r hr hcodim g).1.2.2.2).comp (coefficientConeXt X I r hr hcodim g).subtype) (κ m) =
        novikov_ring.actualNovikovGrading (smoothCenterBlowupVariety X I r hr hcodim).over
          (TopologicalSpace.dim (smoothCenterBlowupVariety X I r hr hcodim).over.left) m)
      (hT : (coneBulkGradedCompletion ℂ (Polynomial ℂ)
          (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2))
          (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
          (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)))
          (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
          (coefficientConeXt X I r hr hcodim g) (((coefficientCurveLattice X I r hr hcodim g).1.2.2.2).comp (coefficientConeXt X I r hr hcodim g).subtype) (ℓXt.comp (coefficientConeXt X I r hr hcodim g).subtype) nonneg db).algebra = (Rings).2.2.1),
      (∀ m, (κ m).1 = (properNumericalCurvePushforward I.blowUpπ
          (rfl : I.blowUpπ ≫ X.over.hom = I.blowUpπ ≫ X.over.hom) m.1,
        ![0, -degreeOnNumericalQuotient (smoothCenterBlowupVariety X I r hr hcodim).over.hom
            g.ordinaryCartier.toInvertibleSheaf.dual m.1,
          degreeOnNumericalQuotient (smoothCenterBlowupVariety X I r hr hcodim).over.hom
            g.ordinaryCartier.toInvertibleSheaf.dual m.1])) ∧
      ∀ z, (Ebulk).2 z = (novikovBulkSubstitution_exists
        (smoothCenterBlowupVariety X I r hr hcodim) AXt hAXt LXt φXt eXt hφXt hunitXt db jXt
        hjXt hdegreeXt (coefficientConeXt X I r hr hcodim g) (((coefficientCurveLattice X I r hr hcodim g).1.2.2.2).comp (coefficientConeXt X I r hr hcodim g).subtype)
        (ℓXt.comp (coefficientConeXt X I r hr hcodim g).subtype) nonneg κ hκ hfinite hdeg (Rings).2.2.1 hT).exists.choose z := by
  classical
  let : IsIntegral I.blowUp := (smoothCenterBlowupVariety X I r hr hcodim).isIntegral
  have nonnegX (x : coefficientConeX X I r hr hcodim g) :
      0 ≤ (ℓX.comp (coefficientConeX X I r hr hcodim g).subtype) x :=
    coefficientWeightNonneg hℓX x
  have nonnegXt (x : coefficientConeXt X I r hr hcodim g) :
      0 ≤ (ℓXt.comp (coefficientConeXt X I r hr hcodim g).subtype) x :=
    coefficientWeightNonneg hℓXt x
  let data := kirwanBulkCoefficientData X I r hr hcodim g ω
    ℓX hℓX hiX ℓXt hℓXt hiXt db nonnegX nonnegXt
  let facts := data.choose_spec.choose_spec
  refine ⟨data.choose_spec.choose, facts.2.1, facts.2.2.2.2.2.1, facts.2.2.2.1, facts.2.2.2.2.2.2.1.2,
    facts.2.2.2.2.2.2.2.2, fun z => ?_⟩
  exact DFunLike.congr_fun (coefficientExtensions_snd_eq X I r hr hcodim g ω ℓX hℓX hiX
    ℓXt hℓXt hiXt db AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt) z

end

end HodgeAtoms
