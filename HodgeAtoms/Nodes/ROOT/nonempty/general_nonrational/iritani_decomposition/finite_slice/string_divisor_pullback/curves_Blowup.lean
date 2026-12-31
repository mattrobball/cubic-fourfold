module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_grading_ofBlowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.curve_weight_ofBlowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.curve_degree_bound

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

attribute [local irreducible] actualZBulkSeriesRing equivariantCurveLattice oneCycleGroup
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] degreewiseCompletionCanonicalMap coneBulkCoefficient
attribute [local irreducible] blowupCoefficientRings blowupTargetCompletion blowupLaurent
section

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
  (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
  (AXt : InvertibleSheaf (smoothCenterBlowupVariety X I r hr hcodim).scheme)
  (hAXt : IsAmple (smoothCenterBlowupVariety X I r hr hcodim).scheme AXt)
  (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
    Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
  (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
  (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
    (TopCat.of (ComplexPoint X.over))))
  (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
  (hdegreeX : ∀ i, db (jX i) = eX i)
  (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
    Singular.Cohomology ℚ (TopCat.of
      (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
  (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
  (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
    (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))))
  (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
  (hdegreeXt : ∀ i, db (jXt i) = eXt i)

local notation "Xt" => smoothCenterBlowupVariety X I r hr hcodim

local notation "Ebulk" => coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
  AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
  LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt

local notation "Rings" => blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db

local notation "Tc" => blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω db

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

/-- For the Blowup Laurent coefficient map, the images of effective curve monomials have
bidegree (Novikov degree, zero). At each filtration cutoff and fixed Novikov degree, only
finitely many such classes have images outside the filtration ideal. -/
theorem blowupCurveImages_degree_finite
    {grading : ℤ × ZMod 2 → Submodule ℂ 𝔸}
    {𝒜 : ZMod 2 → Submodule ℂ 𝔸} {F : ℕ → Ideal 𝔸}
    (hG : IsActualConeBulkStructure (Tc).2.2.2
      ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))
      grading 𝒜 F) (n : ℤ) :
    let Q := fun c => ((((Rings).2.2.2.2.2.2.2.1).1.hom).toRingHom.comp (Ebulk).2)
      (actualZBulkCurveMonomial (Xt) AXt hAXt LXt φXt eXt hφXt hunitXt c)
    let D := fun c => actualNovikovGrading (Xt).over (TopologicalSpace.dim (Xt).over.left) c
    (∀ c, Q c ∈ grading (D c, 0)) ∧
      ∀ m, {c | Q c ∉ F m ∧ D c = n}.Finite := by
  intro Q D
  have hA := blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db
  have hw := (blowupTargetCompletion_weight_bounds (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2
  have hv := laurentCoefficientMap_curveMonomial_value_ofBlowup
      X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
      AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
  have hf := isLaurentCoefficientMap_ofBlowup_curve_wt_deg_finite
      X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
      AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
  have hn : (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0 := by split <;> decide
  exact finite_curveImages_of_degree_bound
    (degA := if Even (r : ℤ) then (-2 : ℤ) else -1)
    (laur := blowupLaurent ℂ (r : ℤ)) (C := (Tc).1)
    (degC := (Tc).2.1) (wt := (Tc).2.2.1) (d := db) (data := (Tc).2.2.2)
    (A := 𝔸) (I := effectiveNumericalCurveClasses (Xt).over.hom)
    hA hn grading 𝒜 F hG hw Q D hv hf n

end

end HodgeAtoms
