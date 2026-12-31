module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.coefficient_extension_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.first_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.clause_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.clause_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.base_ring_form
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.coordinates.api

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
attribute [local irreducible] coefficientExtensions blowupTargetCompletion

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

local notation "Tc" => blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω db

set_option cleanup.letToHave false in
/-- One target coefficient of the image of a base Novikov series under the base coefficient
extension is the sum of the coefficients of the series over the curve class it names. -/
theorem coefficientExtensions_base_novikov_coefficient
    (f : novikovRing ℂ X.over (TopologicalSpace.dim X.over.left) AX hAX)
    (y' : _)
    (hy' : HEq (((Rings).2.2.2.2.2.2.1).1.hom
      ((Ebulk).1 ((actualNovikovToBulk X AX hAX LX φX eX hφX hunitX).hom f))) y')
    (c : (Tc).1)
    (mb : ({k : {a : ℕ // 0 < a} // Even (db k)} →₀ ℕ) ×
      Finset {k : {a : ℕ // 0 < a} // Odd (db k)}) (m : ℕ) (k : ℤ) :
    letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
    letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
    (Function.support fun δ : effectiveNumericalCurveClasses X.over.hom =>
        if c.val = (δ.val, 0) ∧ mb = (0, ∅) ∧ m = 0 ∧ k = 0 then f.val.coeff δ else 0).Finite ∧
      (blowupLaurent ℂ (r : ℤ)).2.2.2.2.coefficient m k
          (coneBulkCoefficient (Tc).2.2.2 c mb y') =
        ∑ᶠ δ : effectiveNumericalCurveClasses X.over.hom,
          if c.val = (δ.val, 0) ∧ mb = (0, ∅) ∧ m = 0 ∧ k = 0 then f.val.coeff δ else 0 := by
  classical
  let : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  let : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  have nonneg (x : coefficientConeX X I r hr hcodim g) :
      0 ≤ (ℓX.comp (coefficientConeX X I r hr hcodim g).subtype) x :=
    coefficientWeightNonneg hℓX x
  refine (coefficientExtensions_fst_exists_substitution X I r hr hcodim g ω ℓX hℓX hiX
    ℓXt hℓXt hiXt db AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt nonneg).elim fun κ h => h.elim fun hκ h =>
      h.elim fun hfin h => h.elim fun hdeg h => h.elim fun hTs h => ?_
  have hs' : (coefficientCurveLattice X I r hr hcodim g).2.2.2.1 =
      ramificationIndex (r : ℤ) (by exact_mod_cast hr) :=
    equivariantCurveLattice_ramificationIndex ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g _
  have hs : (coefficientCurveLattice X I r hr hcodim g).2.2.2.1 ≠ 0 :=
    hs' ▸ ramificationIndex_ne_zero_of_two_le _ _
  have G0 := coefficient_clause_of_novikov_substitution
    (Y := X) (A := AX) (hA := hAX) (L := LX) (φ := φX) (e := eX) (hφ := hφX)
    (hunit := hunitX) (d := db) (j := jX) (hj := hjX) (hdegree := hdegreeX)
    (NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker))
    (C := coefficientConeX X I r hr hcodim g)
    (degC := (coefficientCurveLattice X I r hr hcodim g).1.2.2.2.comp (coefficientConeX X I r hr hcodim g).subtype)
    (wt := ℓX.comp (coefficientConeX X I r hr hcodim g).subtype) (hwt := nonneg)
    (κ := κ) (hκ := hκ) (hfinite := hfin) (hdeg := hdeg)
    (T := (Rings).2.1) (hT := hTs)
    (f := f)
  have hx := h.2 ((actualNovikovToBulk X AX hAX LX φX eX hφX hunitX).hom f)
  have G1 := G0 _ hx hs c.val k mb m
  have B := fun y hxy => coefficientExtensions_base_ring_coefficient X I r hr hcodim g ω ℓX hℓX ℓXt
      hℓXt db nonneg ((Ebulk).1 ((actualNovikovToBulk X AX hAX LX φX eX hφX hunitX).hom f))
      y hxy y' hy' c mb m k
  have G2 := G1 _ B
  have h1 (δ : effectiveNumericalCurveClasses X.over.hom) := (congrArg
    (fun v => (blowupSubstitutionCoordinates _ (coefficientCurveLattice X I r hr hcodim g).2.2.2.1).1 v)
    (h.1 δ)).trans (blowupSubstitutionCoordinates_base _ _ _).1
  have h2 (δ : effectiveNumericalCurveClasses X.over.hom) := (congrArg
    (fun v => (blowupSubstitutionCoordinates _ (coefficientCurveLattice X I r hr hcodim g).2.2.2.1).2 v)
    (h.1 δ)).trans (blowupSubstitutionCoordinates_base _ _ _).2
  have G3 := G2 (fun δ => (δ.val, 0)) (fun _ => 0) h1 h2
    (P := fun δ => c.val = (δ.val, 0) ∧ mb = (0, ∅) ∧ m = 0 ∧ k = 0)
    (iP := fun _ => Classical.propDecidable _)
    (fun δ => Iff.rfl)
  clear G2 B G1 hx G0 h1 h2 hs hs' h hTs
  refine Eq.mp ?_ G3
  congr! (config := { closePre := true, closePost := false, preTransparency := .none,
                      transparency := .none, typeEqs := true, sameFun := true }) 8

end

end HodgeAtoms
