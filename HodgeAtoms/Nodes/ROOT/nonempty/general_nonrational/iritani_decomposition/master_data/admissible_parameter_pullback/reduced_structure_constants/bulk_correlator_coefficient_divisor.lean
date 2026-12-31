module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Exp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.interleavings
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.one_list
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.coefficient_sum_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.append_delete
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.delete_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.divisor_equation_numerical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.numerical_pairing_represented
import TauCeti.RingTheory.PowerSeries.Exp.Basic
import HodgeAtoms.Blueprint.Attr

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical DirectSum

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring

set_option cleanup.letToHave false in
/-- Divisor descent for the signed bulk correlator coefficient: at a profile with zero
unit exponent, deleting the divisor slots multiplies the coefficient by the product of
the rescaled-exponential coefficients of the numerical pairings with the divisor
classes. -/
@[blueprint "bulk_correlator_coefficient_divisor"]
theorem bulkCorrelatorCoefficient_divisor
    (Y : SmoothProjectiveComplexVariety)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : IsAmple Y.scheme A) (L : ℕ)
    (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
    (deg : Fin (L + 1) → ℕ)
    (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over)))) :
    letI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
    letI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
      inferInstanceAs (LocallyOfFiniteType Y.structureMap)
    let N := TopologicalSpace.dim Y.over.left
    letI : SmoothOfRelativeDimension N Y.over.hom :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
    letI : T2Space (ComplexPoint Y.over) :=
      ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
        ProjectiveSpace.Presentation.pair_mem_affineOpen
          (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.over.hom))) z w)
    letI : SecondCountableTopology (ComplexPoint Y.over) :=
      ComplexPoint.secondCountableTopology Y.over
    let X := TopCat.of (ComplexPoint Y.over)
    let M := effectiveNumericalCurveClasses Y.over.hom
    let R := novikovRing ℂ Y.over N A hA
    let pieces : ℤ → Submodule ℂ R := fun v =>
      (TauCeti.NovikovSeries.gradeBy ℂ (energyOnEffectiveNumericalClasses Y.over.hom A)
        (actualNovikovGrading Y.over N) v).comap R.val.toLinearMap
    let J := Fin (L + 1)
    let isReduced : J → Prop := fun t => t ≠ 0 ∧ deg t ≠ 2
    let J' := {t : J // isReduced t}
    let finiteReduced : Fintype J' := Fintype.ofFinite J'
    let orderReduced : LinearOrder J' := inferInstanceAs (LinearOrder {t : J // isReduced t})
    let D := {t : J // t ≠ 0 ∧ deg t = 2}
    let shift : J → ℤ := fun t => 2 - (deg t : ℤ)
    let parity : J → ZMod 2 := fun t => (deg t : ZMod 2)
    let shift' : J' → ℤ := fun t => shift t.1
    let parity' : J' → ZMod 2 := fun t => parity t.1
    let Index := {I : J →₀ ℕ // ∀ t, parity t = 1 → I t ≤ 1}
    let Index' := {I : J' →₀ ℕ // ∀ t, parity' t = 1 → I t ≤ 1}
    let data := finiteSuperPowerSeries Y A hA L φ deg hφ hunit
    let grading : GradedAlgebra pieces := data.choose
    let hEven : ∀ w : ℤ, Odd w → pieces w = ⊥ := data.choose_spec.1
    let hParity : ∀ t, (shift t : ZMod 2) = parity t := data.choose_spec.2.1
    let hParity' : ∀ t, (shift' t : ZMod 2) = parity' t := fun t => hParity t.1
    let restrictIndex : Index → Index' := fun I =>
      ⟨Finsupp.subtypeDomain isReduced I.1, fun t ht => I.2 t.1 ht⟩
    let extendIndex (I : Index') (t : J) : ℕ :=
      if ht : isReduced t then I.1 ⟨t, ht⟩ else 0
    let pairing := (numericalPairing Y.over N).2.choose
    let divisorClass := fun t : D =>
      let x := DirectSum.component ℚ ℕ (fun r => ↥(Singular.Cohomology ℚ X r)) 2 (φ t.1)
      let xQ := (cochainModelComparison ℚ X 2).hom x
      let xLift := (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℚ X).1 2).inv.hom xQ
      let yLift := (complexCoefficients (ComplexPoint Y.over) 2).1.1 xLift
      (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℂ X).1 2).hom.hom yLift
    let divisorExponential (t : D) (d : M) : PowerSeries ℂ :=
      PowerSeries.rescale (pairing (divisorClass t) d.1) (PowerSeries.exp ℂ)
    ∀ i j k : J, ∀ (d : M) (I : Index), I.1 0 = 0 →
      bulkCorrelatorCoefficient Y φ deg hφ i j k d I.1 =
        bulkCorrelatorCoefficient Y φ deg hφ i j k d (extendIndex (restrictIndex I)) *
          ∏ t : D, PowerSeries.coeff (I.1 t.1) (divisorExponential t d) := by
  intro N X M R pieces J isReduced J' finiteReduced orderReduced D shift parity shift' parity'
    Index Index' data grading hEven hParity hParity' restrictIndex extendIndex pairing divisorClass
    divisorExponential i j k d I hI0
  classical
  letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  let H : ℕ → Type := fun r =>
    ↥(X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)
  let γ : J → ⨁ r : ℕ, H r := fun t => bulkCorrelatorInsertion Y φ t
  let w : J → ℤ := fun t => (deg t : ℤ)
  let epsExp : (len : ℕ) → (Fin len → J) → ℕ := fun len ℓ =>
    ∑ a : Fin len, deg (ℓ a) * (deg i + deg j + deg k +
      ∑ b ∈ Finset.univ.filter (· < a), deg (ℓ b))
  let epsFun : (len : ℕ) → (Fin len → J) → ℤˣ := fun len ℓ => (-1 : ℤˣ) ^ epsExp len ℓ
  let Ac : (len : ℕ) → (Fin len → J) → ℂ := fun len ℓ =>
    numericalPrimaryCorrelator Y (3 + len) d (Fin.append ![γ i, γ j, γ k] (fun a => γ (ℓ a)))
  have hunfold : ∀ P : J → ℕ,
      bulkCorrelatorCoefficient Y φ deg hφ i j k d P = bulkCoefficient w Ac epsFun P := by
    intro P
    simp only [bulkCorrelatorCoefficient]
    rfl
  let S : Finset J := Finset.univ.filter (fun t : J => t ≠ 0 ∧ deg t = 2)
  have hSeven : ∀ t ∈ S, Even (deg t) := by
    intro t ht
    have h2 : deg t = 2 := (Finset.mem_filter.mp ht).2.2
    rw [h2]
    exact ⟨1, rfl⟩
  let If : J → ℕ := fun t => I.1 t
  have hIred_eq : ∀ t : J,
      extendIndex (restrictIndex I) t = if t ∈ S then 0 else If t := by
    intro t
    dsimp only [If, S, extendIndex, restrictIndex, isReduced]
    by_cases ht0 : t = 0
    · subst ht0
      have hnotS : ¬ ((0 : J) ≠ 0 ∧ deg 0 = 2) := by simp
      simp [hnotS, hI0]
    · by_cases hdeg : deg t = 2
      · have hmem : t ∈ Finset.univ.filter (fun s : J => s ≠ 0 ∧ deg s = 2) := by
          simp [ht0, hdeg]
        have hnotred : ¬ (t ≠ 0 ∧ deg t ≠ 2) := fun h => h.2 hdeg
        simp [hmem, hnotred]
      · have hmem : ¬ t ∈ Finset.univ.filter (fun s : J => s ≠ 0 ∧ deg s = 2) := by
          simp [ht0, hdeg]
        have hred : t ≠ 0 ∧ deg t ≠ 2 := ⟨ht0, hdeg⟩
        simp [hmem, hred]
        rfl
  let pairingLabel : J → ℂ := fun t =>
    if ht : t ≠ 0 ∧ deg t = 2 then pairing (divisorClass ⟨t, ht⟩) d.1 else 0
  haveI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  haveI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  haveI : SmoothOfRelativeDimension N Y.over.hom :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  haveI : T2Space (ComplexPoint Y.over) :=
    ComplexPoint.t2Space_of_pair_mem_affineOpen Y.over (fun z w =>
      ProjectiveSpace.Presentation.pair_mem_affineOpen
        (Classical.choice (AlgebraicGeometry.IsProjective.nonempty_presentation (f := Y.over.hom))) z w)
  haveI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  have hAc_div : ∀ {m : ℕ} (ℓ : Fin (m + 1) → J) (a : Fin (m + 1)),
      ℓ a ∈ S → Ac (m + 1) ℓ = pairingLabel (ℓ a) * Ac m (fun i => ℓ (a.succAbove i)) := by
    intro m ℓ a hmem
    have hdiv : ℓ a ≠ 0 ∧ deg (ℓ a) = 2 := (Finset.mem_filter.mp hmem).2
    have h := numericalPrimaryCorrelator_append_divisor_delete
      Y A hA N L φ deg hφ d i j k m ℓ a hdiv
    dsimp only [Ac, pairingLabel]
    rw [dif_pos hdiv]
    simpa only [divisorClass] using h
  have hfac := bulkCoefficient_divisor_factor deg i j k S hSeven Ac pairingLabel hAc_div If
  have hfac' : bulkCoefficient w Ac epsFun If =
      bulkCoefficient w Ac epsFun (fun t => if t ∈ S then 0 else If t) *
        ∏ t ∈ S, pairingLabel t ^ If t / ((If t).factorial : ℂ) := by
    simpa only [w, epsExp, epsFun] using hfac
  have hcoeff : ∀ (c : ℂ) (n : ℕ),
      PowerSeries.coeff n (PowerSeries.rescale c (PowerSeries.exp ℂ)) =
        c ^ n / (n.factorial : ℂ) := by
    intro c n
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp_eq_inv_factorial, div_eq_mul_inv]
  let hterm : J → ℂ := fun t =>
    if ht : t ≠ 0 ∧ deg t = 2 then
      PowerSeries.coeff (If t) (divisorExponential ⟨t, ht⟩ d)
    else 1
  have hprodS : (∏ t : D, PowerSeries.coeff (If t.1) (divisorExponential t d)) =
      ∏ t ∈ S, hterm t := by
    rw [Finset.prod_subtype (p := fun t : J => t ≠ 0 ∧ deg t = 2) S
      (fun t => by simp [S]) hterm]
    refine Finset.prod_congr rfl fun t _ => ?_
    dsimp only [hterm]
    rw [dif_pos t.2]
  have hprodD : (∏ t : D, PowerSeries.coeff (I.1 t.1) (divisorExponential t d)) =
      ∏ t ∈ S, pairingLabel t ^ If t / ((If t).factorial : ℂ) := by
    calc (∏ t : D, PowerSeries.coeff (I.1 t.1) (divisorExponential t d))
        = ∏ t : D, PowerSeries.coeff (If t.1) (divisorExponential t d) := by
            refine Finset.prod_congr rfl fun t _ => ?_
            rw [show If t.1 = I.1 t.1 from rfl]
      _ = ∏ t ∈ S, hterm t := hprodS
      _ = ∏ t ∈ S, pairingLabel t ^ If t / ((If t).factorial : ℂ) := by
            refine Finset.prod_congr rfl fun t ht => ?_
            have hdiv : t ≠ 0 ∧ deg t = 2 := (Finset.mem_filter.mp ht).2
            dsimp only [hterm]
            rw [dif_pos hdiv]
            have hpair : pairingLabel t = pairing (divisorClass ⟨t, hdiv⟩) d.1 := by
              dsimp only [pairingLabel]
              rw [dif_pos hdiv]
            rw [hpair]
            exact hcoeff _ _
  rw [hunfold (I.1), hunfold (extendIndex (restrictIndex I))]
  rw [hprodD]
  have hIred_fun : (extendIndex (restrictIndex I) : J → ℕ) =
      fun t => if t ∈ S then 0 else If t := funext hIred_eq
  rw [hIred_fun]
  change bulkCoefficient w Ac epsFun If =
    bulkCoefficient w Ac epsFun (fun t => if t ∈ S then 0 else If t) *
      ∏ t ∈ S, pairingLabel t ^ If t / ((If t).factorial : ℂ)
  exact hfac'

end HodgeAtoms
