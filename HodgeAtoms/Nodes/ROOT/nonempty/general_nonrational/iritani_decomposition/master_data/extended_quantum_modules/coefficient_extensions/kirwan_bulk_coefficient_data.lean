module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
public import Hironaka.Scheme.BlowUpSequence.SmoothCenter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.AlgebraicTopology.MooreComplex

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped BigOperators Classical TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open BlowupCoefficientRings
open Nodes.«def».proper_numerical_curve_pushforward
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
  (AmpleRealDivisorClass)

local notation "Base" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
set_option quotPrecheck false in
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

attribute [local irreducible] Scheme.IdealSheafData.blowUp in
set_option cleanup.letToHave false in
/-- Extract the degree, finiteness and target identification needed to reindex
signed bulk coefficients along the two Kirwan embeddings. -/
theorem kirwanBulkCoefficientData
    (X : SmoothProjectiveComplexVariety)
    (I : X.over.left.IdealSheafData) [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    [AlgebraicGeometry.IsIntegral I.blowUp]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp) :
  let nX := TopologicalSpace.dim X.over.left
  let hSmooth := smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom nX I
  letI : SmoothOfRelativeDimension nX (I.blowUpπ ≫ X.over.hom) := hSmooth
  let Xt : SmoothProjectiveComplexVariety :=
    { scheme := I.blowUp
      structureMap := I.blowUpπ ≫ X.over.hom
      smooth := SmoothOfRelativeDimension.smooth nX _
      projective := (blowup_projectivity (X := X.over) I).2 }
  let lat := equivariantCurveLattice ℂ X.over I r hr hcodim (standardProjectiveLineScalingAction Base) g
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let Λ := NX × (Fin 3 → ℤ)
  let CX : AddSubmonoid Λ := lat.2.1.2.1
  let CXt : AddSubmonoid Λ := lat.2.1.2.2
  let degree : Λ →+ ℤ := lat.1.2.2.2
  let inInteriorDual (C : AddSubmonoid Λ) (ℓ : Λ →+ ℝ) : Prop :=
    ℓ ∈ @interior (Λ →+ ℝ)
      (TopologicalSpace.induced (fun f : Λ →+ ℝ => (f : Λ → ℝ)) inferInstance)
      {f | ∀ c : C, 0 ≤ f c.val}
  ∀ (ℓX : Λ →+ ℝ) (hℓX : ∀ x ∈ CX, x ≠ 0 → 0 < ℓX x) (hiX : inInteriorDual CX ℓX)
      (ℓXt : Λ →+ ℝ) (hℓXt : ∀ x ∈ CXt, x ≠ 0 → 0 < ℓXt x) (hiXt : inInteriorDual CXt ℓXt)
      (d : {a : ℕ // 0 < a} → ℕ)
      (nonnegX : ∀ x : CX, 0 ≤ ℓX x.val) (nonnegXt : ∀ x : CXt, 0 ≤ ℓXt x.val),
    letI : AlgebraicGeometry.IsIntegral Xt.over.left := inferInstanceAs (AlgebraicGeometry.IsIntegral I.blowUp)
    letI : IsProper Xt.over.hom := by
      change IsProper (I.blowUpπ ≫ X.over.hom)
      let : IsProjective (I.blowUpπ ≫ X.over.hom) := Xt.projective
      infer_instance
    letI : Smooth Xt.over.hom := Xt.smooth
    let targets := blowupCoefficientRings ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d
    let zGrading : ℤ → Submodule ℂ (Polynomial ℂ) :=
      AddMonoidAlgebra.gradeBy ℂ (multiplesHom ℤ 2)
    let bulk := fun (C : AddSubmonoid Λ) (w : C →+ ℝ) (hn : ∀ x, 0 ≤ w x) =>
      coneBulkGradedCompletion ℂ (Polynomial ℂ) zGrading
        (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
        (SetLike.one_mem_graded zGrading) (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2)
        C (degree.comp C.subtype) w hn d
    letI : IsProper I.blowUpπ := by
      let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
      exact Scheme.IdealSheafData.blowUp.isProper_π I
    let push := properNumericalCurvePushforward I.blowUpπ
      (rfl : I.blowUpπ ≫ X.over.hom = Xt.over.hom)
    let exceptionalDegree :=
      degreeOnNumericalQuotient Xt.over.hom g.ordinaryCartier.toInvertibleSheaf.dual
    ∃ (κX : effectiveNumericalCurveClasses X.over.hom →+ CX)
      (κXt : effectiveNumericalCurveClasses Xt.over.hom →+ CXt),
      Function.Injective κX ∧ Function.Injective κXt ∧
      (∀ m, degree (κX m).val = novikov_ring.actualNovikovGrading X.over nX m) ∧
      (∀ m, degree (κXt m).val = novikov_ring.actualNovikovGrading Xt.over
        (TopologicalSpace.dim Xt.over.left) m) ∧
      (∀ B : ℝ, {m | ℓX (κX m).val ≤ B}.Finite) ∧
      (∀ B : ℝ, {m | ℓXt (κXt m).val ≤ B}.Finite) ∧
      ((bulk CX (ℓX.comp CX.subtype) nonnegX).algebra = targets.2.1 ∧
        (bulk CXt (ℓXt.comp CXt.subtype) nonnegXt).algebra = targets.2.2.1) ∧
      (∀ m, (κX m).val = (m.val, 0)) ∧
      (∀ m, (κXt m).val =
        (push m.val, ![0, -exceptionalDegree m.val, exceptionalDegree m.val])) := by
  intro nX hSmooth Xt lat NX Λ CX CXt degree inInteriorDual
  intro ℓX hℓX hiX ℓXt hℓXt hiXt d nonnegX nonnegXt targets zGrading bulk push exceptionalDegree
  letI : AlgebraicGeometry.IsIntegral Xt.over.left := inferInstanceAs (AlgebraicGeometry.IsIntegral I.blowUp)
  letI : IsProper Xt.over.hom := by
    change IsProper (I.blowUpπ ≫ X.over.hom)
    let : IsProjective (I.blowUpπ ≫ X.over.hom) := Xt.projective
    infer_instance
  letI : Smooth Xt.over.hom := Xt.smooth
  let landing := kirwanNovikovLanding X.over I r hr hcodim g
  let κX := landing.choose
  let κXt := landing.choose_spec.choose
  let facts := landing.choose_spec.choose_spec
  let injX := facts.1
  let injXt := facts.2.1
  let gradingAndLanding := facts.2.2.2.2.2.2
  let landingAndRings := gradingAndLanding.2.2
  let rings := landingAndRings.2.2 ω ℓX hℓX ℓXt hℓXt d nonnegX nonnegXt
  let finiteX := (landingAndRings.1 ℓX hiX).1
  let finiteXt := (landingAndRings.2.1 ℓXt hiXt).1
  have gradingDimension (Y : Over Base) [IsProper Y.hom] (a b : ℕ)
      [SmoothOfRelativeDimension a Y.hom] [SmoothOfRelativeDimension b Y.hom]
      (hab : a = b) (m : effectiveNumericalCurveClasses Y.hom) :
      novikov_ring.actualNovikovGrading Y a m = novikov_ring.actualNovikovGrading Y b m := by
    subst b
    rfl
  let hdim := Hironaka.Resolution.exists_smoothOfRelativeDimension_of_irreducibleSpace X.over.hom
  letI := hdim.choose_spec
  letI : SmoothOfRelativeDimension hdim.choose Xt.over.hom :=
    smoothOfRelativeDimension_blowUpπ_comp_of_smooth X.over.hom hdim.choose I
  have hnX : nX = hdim.choose := SmoothOfRelativeDimension.dim_eq (f := X.over.hom) _
  have hnXt : TopologicalSpace.dim Xt.over.left = hdim.choose :=
    SmoothOfRelativeDimension.dim_eq (f := Xt.over.hom) _
  have degreeX (m : effectiveNumericalCurveClasses X.over.hom) :
      (degree.comp CX.subtype) (κX m) = novikov_ring.actualNovikovGrading X.over nX m :=
    (gradingAndLanding.1 m).trans (gradingDimension X.over _ _ hnX.symm m)
  have degreeXt (m : effectiveNumericalCurveClasses Xt.over.hom) :
      (degree.comp CXt.subtype) (κXt m) =
        novikov_ring.actualNovikovGrading Xt.over (TopologicalSpace.dim Xt.over.left) m :=
    (gradingAndLanding.2.1 m).trans (gradingDimension Xt.over _ _ hnXt.symm m)
  exact ⟨κX, κXt, injX, injXt, degreeX, degreeXt, finiteX, finiteXt, rings,
    facts.2.2.1, facts.2.2.2.1⟩

end HodgeAtoms
