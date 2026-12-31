module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterDegenerationGeometryStandard
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.proper_pushforward_effective
import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
public import Mathlib.Analysis.Complex.Polynomial.Basic

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.«def».proper_numerical_curve_pushforward

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "BulkIndex[" d "]" =>
  (({k : {n : ℕ // 0 < n} // Even (d k)} →₀ ℕ) ×
    Finset {k : {n : ℕ // 0 < n} // Odd (d k)})

/-- A coefficient killed by both character multipliers is supported on the effective base
curve image in the actual blowup target completion. -/
@[blueprint "iritani_character_support"]
theorem iritaniCharacterSupportOfKilled
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    (db : {k : ℕ // 0 < k} → ℕ) :
    let tc := blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) (masterDegenerationGeometryStandard g) ω db
    let R := coneBulkCompletedAlgebra tc.2.2.2
    letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
    letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
    ∀ (f : R),
    let coeff (f : R) (c : tc.1) (mb : BulkIndex[db]) (m : ℕ) (k : ℤ) : ℂ :=
      (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 m k (coneBulkCoefficient tc.2.2.2 c mb f)
    (∀ (c : tc.1) mb m k,
      (c.val.2 0 : ℂ) * coeff f c mb m k = 0 ∧
      ((c.val.2 1 + c.val.2 2 : ℤ) : ℂ) * coeff f c mb m k = 0) →
    ∀ c : tc.1,
      (¬ ∃ d : effectiveNumericalCurveClasses X.over.hom, c.val = (d.val, 0)) →
      ∀ mb m k, coeff f c mb m k = 0 := by
  classical
  intro tc R f coeff hf

  let P1 : Over Base := Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
  let XP1 : Over Base := X.over ⊗ P1
  have hpr1 : IsProper (fst X.over P1).left := by
    change IsProper (pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) Base))
    infer_instance
  have hXP1 : IsProper XP1.hom := by
    rw [← Over.w (fst X.over P1)]
    infer_instance
  let phiHat := (masterBlowupCentre X.over I).blowUpπ
  have hphiHat : IsProper phiHat := by
    let := LocallyOfFiniteType.isLocallyNoetherian XP1.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  let w := phiHat ≫ XP1.hom
  have hw : IsProper w := inferInstance
  let MW : AddSubmonoid _ := effectiveNumericalCurveClasses w
  let lat :=
    Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
      ℂ X.over I r hr hcodim (standardProjectiveLineScalingAction Base)
      (masterDegenerationGeometryStandard g)
  let coord := lat.1.2.1

  have hQ : tc.1 = MW.map coord := by
    change lat.2.1.1 = MW.map coord
    exact (Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice_coordinates
      ℂ X.over I r hr hcodim (standardProjectiveLineScalingAction Base)
      (masterDegenerationGeometryStandard g)).2
  have hfst (δ : _) : (coord δ).1 =
      properNumericalCurvePushforward (fst X.over P1).left
        (Over.w (fst X.over P1))
        (properNumericalCurvePushforward phiHat rfl δ) := rfl
  have heff (δ : _) (hδ : δ ∈ MW) :
      (coord δ).1 ∈ effectiveNumericalCurveClasses X.over.hom := by
    letI := hpr1
    letI := hXP1
    letI := hphiHat
    letI := hw
    rw [hfst δ]
    apply SourceMapInjective.properPushforward_mem_effective
    exact SourceMapInjective.properPushforward_mem_effective phiHat rfl hδ
  have h2 (δ : _) : (coord δ).2 2 = 0 := rfl
  have hzero (δ : _) (hx : (coord δ).2 0 = 0) (hy : (coord δ).2 1 = 0) :
      coord δ = ((coord δ).1, 0) := by
    refine Prod.ext rfl (funext fun k => ?_)
    fin_cases k
    · exact hx
    · exact hy
    · exact h2 δ

  intro c hc mb m k
  by_contra hcoeff
  have hcmap : c.val ∈ MW.map coord := by
    rw [← hQ]
    exact c.property
  obtain ⟨δ, hδ, he⟩ := AddSubmonoid.mem_map.mp hcmap
  obtain ⟨hx, hy⟩ := hf c mb m k
  have hx0 : (c.val.2 0 : ℂ) = 0 :=
    (mul_eq_zero.mp hx).resolve_right hcoeff
  have hy0 : ((c.val.2 1 + c.val.2 2 : ℤ) : ℂ) = 0 :=
    (mul_eq_zero.mp hy).resolve_right hcoeff
  have hxZ : c.val.2 0 = 0 := by exact_mod_cast hx0
  have hyZ : c.val.2 1 + c.val.2 2 = 0 := by exact_mod_cast hy0
  have h2c : c.val.2 2 = 0 := by
    rw [← he]
    exact h2 δ
  have hy1 : c.val.2 1 = 0 := by omega
  have hxδ : (coord δ).2 0 = 0 := by rw [he]; exact hxZ
  have hyδ : (coord δ).2 1 = 0 := by rw [he]; exact hy1
  have heffc : c.val.1 ∈ effectiveNumericalCurveClasses X.over.hom := by
    rw [← he]
    exact heff δ hδ
  have hcEq : c.val = (c.val.1, 0) := by
    calc
      c.val = coord δ := he.symm
      _ = ((coord δ).1, 0) := hzero δ hxδ hyδ
      _ = (c.val.1, 0) := by rw [he]
  exact hc ⟨⟨c.val.1, heffc⟩, hcEq⟩

end HodgeAtoms
