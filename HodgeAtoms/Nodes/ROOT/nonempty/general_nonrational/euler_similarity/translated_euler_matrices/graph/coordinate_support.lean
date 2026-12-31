module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.center_laurent_operators_presented
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_operators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.character_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.curve_derivation_coefficient

public section

open scoped TensorProduct

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

attribute [local irreducible] coneBulkCoefficient

/-- The two master characters force support over effective base curve classes. -/
theorem eulerSupport_of_coordinateDerivations
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (db : {a : ℕ // 0 < a} → ℕ)
    (gKir : degenerationGeometry X.over I
      ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1), projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hg : g = masterDegenerationGeometryStandard gKir) :
    let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db
    letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
    letI := (blowupLaurent ℂ (r : ℤ)).2.2.1
    ∀ (A : AlgCat.{0} ℂ) (τA : TopologicalSpace A) (z a : A)
      (Q : tc.1 → A) (b : {k : ℕ // 0 < k} → A)
      (_hc : LaurentConeBulkCoordinatesOn (if Even (r : ℤ) then (-2 : ℤ) else -1)
        (blowupLaurent ℂ (r : ℤ)) tc.1 tc.2.1 tc.2.2.1 db tc.2.2.2 A τA z a Q b)
      (he : A = coneBulkCompletedAlgebra tc.2.2.2)
      (ops : @LaurentConeBulkOperators A _ _ τA _ _ db z a Q b) (x : A),
    let QW := tc.1
    let χx : QW →+ ℂ := (Int.castAddHom ℂ).comp
      ((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 0).comp ((AddMonoidHom.snd _ _).comp QW.subtype))
    let χy : QW →+ ℂ := (Int.castAddHom ℂ).comp
      (((Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 1) + (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2)).comp
        ((AddMonoidHom.snd _ _).comp QW.subtype))
    (∀ χ ∈ ({χx, χy} : Set (QW →+ ℂ)),
      ops.curveDerivation χ 0 x = 0) →
    let e := (eqToIso he).toAlgEquiv
    ∀ c : tc.1,
      (¬ ∃ d : effectiveNumericalCurveClasses X.over.hom, c.val = (d.val, 0)) →
      ∀ mb m k, (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 m k
        (coneBulkCoefficient tc.2.2.2 c mb (e x)) = 0 := by
  subst g
  intro tc A τA z a Q b hc he ops x QW χx χy hx e
  let : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  let : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  have hdegA : (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0 := by split_ifs <;> decide
  refine iritaniCharacterSupportOfKilled X I r hr hcodim gKir ω db (e x) ?_
  intro c mb m k
  let l := (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 m k
  have vanish (χ : QW →+ ℂ) (hk : ops.curveDerivation χ 0 x = 0) :
      χ c * l (coneBulkCoefficient tc.2.2.2 c mb (e x)) = 0 := by
    have ha0 : ops.curveDerivation χ 0 a = 0 := by
      rw [ops.curveDerivation_a, zero_smul]
    have h := coneBulkCoefficient_of_coordinateDerivation
      _ hdegA (blowupLaurent ℂ (r : ℤ)) tc.1 tc.2.1 tc.2.2.1 db tc.2.2.2
      A τA z a Q b hc χ (ops.curveDerivation χ 0)
      (ops.curveDerivation_continuous χ 0) (ops.curveDerivation_mul χ 0)
      (ops.curveDerivation_z χ 0) ha0 (ops.curveDerivation_Q χ 0) (ops.curveDerivation_b χ 0)
      he c mb x
    rw [hk, map_zero, map_zero] at h
    have hl := (congrArg l h.symm).trans (map_zero l)
    rw [map_smul, smul_eq_mul] at hl
    exact hl
  exact ⟨vanish χx (hx χx (Set.mem_insert _ _)),
    vanish χy (hx χy (Set.mem_insert_of_mem _ (Set.mem_singleton _)))⟩

end HodgeAtoms
