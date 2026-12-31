module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.hodge_of_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.MvPowerSeries.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.scalar_extension_matrix_of_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.center_nilpotent_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.center_translated_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.translated_map_origin

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MvPowerSeries.WithPiTopology
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

section

attribute [local irreducible] fourierInitialConstants masterCenterNormalData blowupTargetCompletion
attribute [local irreducible] coneBulkCoefficient
attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules
attribute [local irreducible] restrictedQuantumEulerOperator

/-- Given the center Hodge basis data, a prescribed origin value `hunit` of the unit
coordinate, and a translated Euler coefficient map on the polynomial coefficient ring, the
matrix of the restricted quantum Euler operator shifted by the Fourier scalar `cj` is
nilpotent after applying the translated evaluation map. -/
theorem center_nilpotent_of_unit_value
    (Z : SmoothProjectiveComplexVariety)
    (AZ : TauCeti.AlgebraicGeometry.InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (d : ℕ) [SmoothOfRelativeDimension d Z.structureMap]
    (LZ : ℕ)
    (φZ : Module.Basis (Fin (LZ + 1)) ℚ
      (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ)
    (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Z.over))))
    (sZ mZ : ℕ) (hmZ : mZ ≤ sZ)
    (kZ : {i : Fin (sZ + 1) // mZ < i.val} → ℕ) (hkZ : ∀ i, 2 ≤ kZ i)
    (SZ : Finset (Fin (LZ + 1)))
    (eSZ : Fin (sZ + 1) ≃ SZ)
    (heSZ0 : (eSZ 0 : Fin (LZ + 1)) = 0)
    (φH : Module.Basis (Fin (sZ + 1)) ℂ (hodgeClassSpaces Z).1.1)
    (degH : Fin (sZ + 1) → ℕ)
    (hφH : ∀ j, ∃ (p : ℕ)
      (a : HodgeStructure.Pure.hodgeClasses p (pureHodgeStructureDegree Z p)),
      degH j = 2 * p ∧
        (φH j).val = DirectSum.of _ (2 * p)
          ((complexCoefficients Z.analyticPoint (2 * p)).1.1 a))
    (hunitH : (φH 0).val = DirectSum.of _ 0
      (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
        (singularCochainULiftIso ℂ (TopCat.of Z.analyticPoint)).1).inv.hom
          (TopCat.singularCohomologyZeroOne (k := ℂ) (TopCat.of Z.analyticPoint))))
    (hdegH : ∀ i, degH i = eC (eSZ i))
    (hdegH2 : ∀ i : Fin (sZ + 1), 1 ≤ i.val → i.val ≤ mZ → degH i = 2)
    (hdegHhigh : ∀ i : {i : Fin (sZ + 1) // mZ < i.val}, degH i.1 = 2 * kZ i)
    (hbasisH : ∀ i, complexPointULiftToBetti Z.over (φH i).val =
      (quantumPoincareBasis Z φZ).1 (eSZ i)) :
    letI : Z.scheme.Over (Spec (CommRingCat.of ℂ)) := OverClass.ofHom Z.structureMap
    letI : IsProper (Z.scheme ↘ Spec (CommRingCat.of ℂ)) :=
      show IsProper Z.structureMap from inferInstance
    letI : SmoothOfRelativeDimension d (Z.scheme ↘ Spec (CommRingCat.of ℂ)) :=
      show SmoothOfRelativeDimension d Z.structureMap from inferInstance
    let ringsZ := coefficientRings (F := ℂ) Z.scheme d AZ hAZ ℂ mZ sZ hmZ kZ hkZ
    let CZ := ↥ringsZ.polynomial
    let RZ := ↥ringsZ.finiteHomogeneous
    let incRZ : RZ →+* CZ := Subring.inclusion ringsZ.finiteHomogeneous_le_polynomial
    let bZ := (quantumPoincareBasis Z φZ).1
    let high : ∀ i : Fin (sZ + 1), mZ < i.val → ∃ k : ℕ, 2 ≤ k ∧ degH i = 2 * k :=
      fun i hi => ⟨kZ ⟨i, hi⟩, hkZ ⟨i, hi⟩, hdegHhigh ⟨i, hi⟩⟩
    let κ := restrictedQuantumEulerOperator Z AZ hAZ sZ mZ hmZ φH degH hφH hunitH hdegH2 high LZ bZ
    ∀ (MY : Type) [AddCommMonoid MY] (ωY : MY →+ ℝ)
      (push : ↥(effectiveNumericalCurveClasses Z.structureMap) →+ MY)
      (hpush : ∀ δ, push δ = 0 → δ = 0)
      (exponent : ↥(effectiveNumericalCurveClasses Z.structureMap) →+ ℤ)
      (σ : Type)
      (s : Fin (sZ + 1) → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
      (c : Fin mZ → ℂ)
      (pairingZ : Fin mZ → ↥(effectiveNumericalCurveClasses Z.structureMap) →+ ℂ)
      (ψ : CZ →+* MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY))
      (hψ : IsTranslatedEulerCoefficientMap
        (energyOnEffectiveNumericalClasses Z.structureMap AZ) ωY
        ringsZ.polynomial push exponent pairingZ
        (Option.elim' (s 0) (fun idx => s idx.1))
        (fun k : Fin mZ => s ⟨k.val + 1, by omega⟩) c ψ)
      (ev : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY) →+* LaurentSeries ℂ)
      (hev : ∀ f, ev f = (MvPowerSeries.coeff 0 f).coeff 0)
      (cj : LaurentSeries ℂ) (hunit : ev (s 0) = cj)
      (J : Type) [Fintype J] [DecidableEq J]
      (w : Module.Basis J ℂ (hodgeClassSpaces Z).1.1),
      ∃ A : Matrix J J RZ,
        IsScalarExtensionMatrix (k := ℂ) κ
          (fun i => complexPointULiftToBetti Z.over (w i).val) (A.map Subtype.val) ∧
        IsNilpotent (A.map ((ev.comp ψ).comp incRZ) - cj • 1) := by
  classical
  letI : Z.scheme.Over (Spec (CommRingCat.of ℂ)) := OverClass.ofHom Z.structureMap
  letI : IsProper (Z.scheme ↘ Spec (CommRingCat.of ℂ)) :=
    show IsProper Z.structureMap from inferInstance
  letI : SmoothOfRelativeDimension d (Z.scheme ↘ Spec (CommRingCat.of ℂ)) :=
    show SmoothOfRelativeDimension d Z.structureMap from inferInstance
  intro ringsZ CZ RZ incRZ bZ high κ MY hMYadd ωY push hpush exponent σ s c pairingZ ψ hψ ev hev cj hunit J hJfin hJdec w
  letI hKfield : Field (LaurentSeries ℂ) := inferInstance
  letI hKalg : Algebra ℂ (LaurentSeries ℂ) := inferInstance
  letI hKchar : CharZero (LaurentSeries ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
  letI hRZring : CommRing RZ := SubringClass.toCommRing ringsZ.finiteHomogeneous
  letI hCZring : CommRing CZ := SubringClass.toCommRing ringsZ.polynomial
  obtain ⟨A, hA_scal⟩ := restrictedEuler_exists_matrix_in_RZ
    Z AZ hAZ d mZ sZ hmZ kZ hkZ φH degH hφH hunitH hdegH2 hdegHhigh LZ bZ J w
  have heC0 : eC 0 = 0 := by
    by_contra hne
    obtain ⟨a, ha⟩ := hφZ 0
    let β : ℕ → Type := fun n =>
      ↥(Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)
    have h0 : DirectSum.of β (eC 0) a =
        DirectSum.of β 0 (Singular.cohomologyUnitZero ℚ
          (TopCat.of (ComplexPoint Z.over))) := by
      rw [← ha, hunitZ]
    have hcomp0 : (DirectSum.of β (eC 0) a) 0 = 0 :=
      DirectSum.of_eq_of_ne (β := β) (eC 0) 0 a (Ne.symm hne)
    have hcomp1 : (DirectSum.of β 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Z.over)))) 0 =
        Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Z.over)) :=
      DirectSum.of_eq_same 0 _
    have hunit0 : Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint Z.over)) = 0 := by
      have hcomp := congrArg (fun x : DirectSum ℕ β => x 0) h0
      rw [hcomp0, hcomp1] at hcomp
      exact hcomp.symm
    have hzero : φZ 0 = 0 := by
      rw [ha, h0, hunit0]
      simp
    exact (φZ.ne_zero 0) hzero
  let V := Option {i : Fin (sZ + 1) // mZ < i.val}
  let Cbar := TauCeti.NovikovSeries (MvPowerSeries V ℂ)
    ↥(effectiveNumericalCurveClasses Z.structureMap)
    (energyOnEffectiveNumericalClasses Z.structureMap AZ)
  letI hCbarRing : CommRing Cbar := TauCeti.NovikovSeries.instCommRing
  letI hCbarAlg : Algebra ℂ Cbar := TauCeti.NovikovSeries.instAlgebra
  let A' : Matrix J J Cbar := A.map Subtype.val
  have hrepP : ∀ l t : J, ∃ q : MvPolynomial V ℂ,
      MvPolynomial.coeToMvPowerSeries.ringHom q = (A' l t).coeff 0 := by
    intro l t
    have hmem : (A l t).1 ∈ ringsZ.polynomial :=
      ringsZ.finiteHomogeneous_le_polynomial (A l t).property
    exact (ringsZ.polynomial_mem_iff (A l t).1).mp hmem 0
  let P : Matrix J J (MvPolynomial V ℂ) := Matrix.of fun l t => Classical.choose (hrepP l t)
  have hPmat : ∀ l t : J, MvPolynomial.coeToMvPowerSeries.ringHom (P l t) = (A' l t).coeff 0 := by
    intro l t
    exact Classical.choose_spec (hrepP l t)
  let idx : Fin (sZ + 1) ↪ Fin (LZ + 1) :=
    ⟨fun l => (eSZ l).val, fun a b h => eSZ.injective (Subtype.ext h)⟩
  have hidx0' : idx 0 = 0 := by
    change (eSZ 0).val = 0
    exact heSZ0
  let u : Fin (LZ + 1) → LaurentSeries ℂ := fun i =>
    if h : i ∈ SZ then ev (s (eSZ.symm ⟨i, h⟩)) else 0
  have hu_idx : ∀ l : Fin (sZ + 1), u (idx l) = ev (s l) := by
    intro l
    have hmem : idx l ∈ SZ := (eSZ l).property
    have hsub : (⟨idx l, hmem⟩ : SZ) = eSZ l := rfl
    simp only [u, dif_pos hmem]
    rw [hsub, eSZ.symm_apply_apply]
  let x : V → LaurentSeries ℂ := Option.elim' (u (idx 0)) (fun t => u (idx t.1))
  let bulk : V → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY ωY) :=
    Option.elim' (s 0) (fun idx => s idx.1)
  have hbulk_eval : ∀ v : V, ev (bulk v) = x v := by
    intro v
    cases v with
    | none =>
      change ev (s 0) = u (idx 0)
      rw [hu_idx 0]
    | some t =>
      change ev (s t.1) = u (idx t.1)
      rw [hu_idx t.1]
  have hP_eval : ∀ l t : J,
      ((ev.comp ψ).comp incRZ) (A l t) =
        MvPolynomial.eval₂ (algebraMap ℂ (LaurentSeries ℂ)) x (P l t) := by
    intro l t
    let f : CZ := incRZ (A l t)
    have hf_mem : f.1 ∈ ringsZ.polynomial := f.property
    have hrepf : ∀ δ : ↥(effectiveNumericalCurveClasses Z.structureMap), ∃ q : MvPolynomial V ℂ,
        MvPolynomial.coeToMvPowerSeries.ringHom q = f.1.coeff δ := by
      intro δ
      exact (ringsZ.polynomial_mem_iff f.1).mp hf_mem δ
    let p : ↥(effectiveNumericalCurveClasses Z.structureMap) → MvPolynomial V ℂ := fun δ =>
      if h : δ = 0 then P l t else Classical.choose (hrepf δ)
    have hp : ∀ δ : ↥(effectiveNumericalCurveClasses Z.structureMap),
        MvPolynomial.coeToMvPowerSeries.ringHom (p δ) = f.1.coeff δ := by
      intro δ
      by_cases h : δ = 0
      · subst h
        simp only [p, dif_pos rfl]
        exact hPmat l t
      · simp only [p, dif_neg h]
        exact Classical.choose_spec (hrepf δ)
    have hp0 : p 0 = P l t := by simp [p]
    have htr := translatedMapOrigin_of_poly_lift
      (ω := energyOnEffectiveNumericalClasses Z.structureMap AZ) (ωY := ωY)
      (R := ringsZ.polynomial) (push := push)
      (hpush := hpush)
      (exponent := exponent) (pairing := pairingZ)
      (bulk := bulk)
      (divisor := fun k : Fin mZ => s ⟨k.val + 1, by omega⟩)
      (constant := c) (ψ := ψ) (hψ := hψ)
      (f := f) (p := p) (hp := hp) (P := P l t) (hp0 := hp0)
      (ev := ev) (hev := hev) (x := x) (hbulk := hbulk_eval)
    change ev (ψ (incRZ (A l t))) =
      MvPolynomial.eval₂ (algebraMap ℂ (LaurentSeries ℂ)) x (P l t)
    exact htr
  let kHigh : {i : Fin (sZ + 1) // mZ < i.val} → ℕ := fun i => kZ i
  let hkHigh : ∀ i : {i : Fin (sZ + 1) // mZ < i.val},
      2 ≤ kHigh i ∧ degH i.1 = 2 * kHigh i := fun i => ⟨hkZ i, hdegHhigh i⟩
  have huv : u (idx 0) = cj := by
    rw [hu_idx 0, hunit]
  have hdegH_center : ∀ i, degH i = eC (idx i) := fun i => hdegH i
  have hbasisH_center : ∀ i, complexPointULiftToBetti Z.over (φH i).val =
      (quantumPoincareBasis Z φZ).1 (idx i) := fun i => hbasisH i
  have hA_scal_center : IsScalarExtensionMatrix (k := ℂ)
      (restrictedQuantumEulerOperator Z AZ hAZ sZ mZ hmZ φH degH hφH hunitH hdegH2
        (fun i hi => ⟨kHigh ⟨i, hi⟩, (hkHigh ⟨i, hi⟩).1, (hkHigh ⟨i, hi⟩).2⟩) LZ
        (quantumPoincareBasis Z φZ).1)
      (fun i => complexPointULiftToBetti Z.over (w i).val)
      (A.map (Subtype.val : RZ → Cbar)) := hA_scal
  have hP_eval_center : ∀ l t : J, ((ev.comp ψ).comp incRZ) (A l t) =
      MvPolynomial.eval₂ (algebraMap ℂ (LaurentSeries ℂ))
        (Option.elim' (u (idx 0)) (fun t => u (idx t.1))) (P l t) := hP_eval
  have hA_nil : IsNilpotent (A.map ((ev.comp ψ).comp incRZ) - cj • 1) := by
    exact center_nilpotent_assembly Z AZ hAZ LZ φZ eC hφZ hunitZ sZ mZ hmZ
      φH degH hφH hunitH hdegH2 kHigh hkHigh idx hidx0' hbasisH_center
      hdegH_center
      (K := LaurentSeries ℂ) u cj heC0 huv J w RZ A
      (Subtype.val : RZ → Cbar) ((ev.comp ψ).comp incRZ) hA_scal_center P hPmat hP_eval_center
  exact ⟨A, hA_scal, hA_nil⟩

end
end HodgeAtoms
