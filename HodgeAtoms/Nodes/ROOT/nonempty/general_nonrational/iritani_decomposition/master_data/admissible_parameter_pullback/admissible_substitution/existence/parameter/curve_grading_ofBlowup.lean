module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.laurent_coefficient_map_public.IsLaurentCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_monomial.canonical_of_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.second_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial.novikov_to_bulk_single.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.substitution_euler_curve_monomial_zfree_novikov_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.blowup_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.blowup_target_completion.api

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.«def».proper_numerical_curve_pushforward
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

attribute [local irreducible] actualZBulkSeriesRing oneCycleGroup blowupTargetCompletion blowupCoefficientRings
attribute [local irreducible] degreewiseCompletionCanonicalMap coneBulkCoefficient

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

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

local notation "Tc" => (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω db)

-- Elaborate the tensor over an arbitrary cone, with the same instances as the coefficient test.
local notation "canonicalCurve" =>
  (fun {degA : ℤ} (L : LaurentGradedCompletionData ℂ 2 degA)
      {M : Type} [AddCommMonoid M] (Q : AddSubmonoid M)
      (degM : Q →+ ℤ) (wt : Q →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ) =>
    letI : CommRing L.carrier := L.commRing
    letI : Algebra ℂ L.carrier := L.algebra
    fun (data : ConeBulkCompletionData ℂ L.carrier L.grading Q degM wt d) (k : Q) (n : ℤ) =>
      degreewiseCompletionCanonicalMap data.quotData
        ((L.presentation.polynomialMap (LaurentPolynomial.T n) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single k (1 : ℂ)) ⊗ₜ[ℂ] 1))

/-- The `Y = X~` case of `laurentCoefficientMap_curveMonomial_value`. -/
theorem laurentCoefficientMap_curveMonomial_value_ofBlowup
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (smoothCenterBlowupVariety X I r hr hcodim).scheme)
    (hAXt : IsAmple (smoothCenterBlowupVariety X I r hr hcodim).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ
        (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)

    (c : effectiveNumericalCurveClasses (smoothCenterBlowupVariety X I r hr hcodim).over.hom) :
    letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
    letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let eTgt : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra Tc.2.2.2 :=
      ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))

    ∃ (k : Tc.1) (n : ℤ),
      (((((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
            (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.2.2.2.2.1).1.hom).toRingHom.comp
          (coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
            AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
            LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).2)
        (actualZBulkCurveMonomial (smoothCenterBlowupVariety X I r hr hcodim) AXt hAXt
          LXt φXt eXt hφXt hunitXt c)) =
        eTgt.symm (canonicalCurve (blowupLaurent ℂ (r : ℤ))
          Tc.1 Tc.2.1 Tc.2.2.1 db Tc.2.2.2 k n) ∧
      Tc.2.1 k + n * (if Even (r : ℤ) then (-2 : ℤ) else -1) =
        actualNovikovGrading (smoothCenterBlowupVariety X I r hr hcodim).over
          (TopologicalSpace.dim (smoothCenterBlowupVariety X I r hr hcodim).over.left) c := by
  classical
  let : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  let : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  let eTgt : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra Tc.2.2.2 :=
    ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
      (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))
  have hphi : IsProper I.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  have hXtprop : IsProper (I.blowUpπ ≫ X.over.hom) :=
    inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  let a := properNumericalCurvePushforward I.blowUpπ
    (rfl : I.blowUpπ ≫ X.over.hom = I.blowUpπ ≫ X.over.hom) c.val
  let e := degreeOnNumericalQuotient (smoothCenterBlowupVariety X I r hr hcodim).over.hom
    g.ordinaryCartier.toInvertibleSheaf.dual c.val
  let s := ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let ν : ℤ := (s : ℤ) * e
  have nonneg (x : coefficientConeXt X I r hr hcodim g) :
      0 ≤ (ℓXt.comp (coefficientConeXt X I r hr hcodim g).subtype) x :=
    coefficientWeightNonneg hℓXt x
  obtain ⟨κXt, _, _, hdeg, _, hval, _⟩ :=
    coefficientExtensions_snd_exists_substitution X I r hr hcodim g ω ℓX hℓX hiX
      ℓXt hℓXt hiXt db AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt nonneg
  let NX := oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
  let lat := equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g
  have hκ : (a, (0 : Fin 3 → ℤ)) ∈ lat.2.1.1 := by
    have hf := blowupFiberClasses_mem_qW ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g
    have hsub := blowupSubstitutionProperties (A := NX) 1 (by norm_num) lat.2.1.1
      (fun _ h => equivariantCurveLattice_qW_snd_two_eq_zero ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g h) hf.1 hf.2
    have hc : (κXt c).val ∈ lat.2.1.2.2 := (κXt c).property
    have hcones := equivariantCurveLattice_cones ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g
    dsimp only [lat] at hc
    rw [hcones.2] at hc
    have hp := hsub.2.2 (κXt c).val hc
    rw [hval c, (blowupSubstitutionCoordinates_exceptional NX 1 a e).1] at hp
    exact hp
  let κ : Tc.1 := ⟨(a, 0), by rw [blowupTargetCompletion_monoid]; exact hκ⟩
  refine ⟨κ, ν, ?_, ?_⟩
  · apply eTgt.eq_symm_apply.mpr
    let x := ((((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.2.2.2.2.1).1.hom).toRingHom.comp
        (coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
          AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).2)
        (actualZBulkCurveMonomial (smoothCenterBlowupVariety X I r hr hcodim)
          AXt hAXt LXt φXt eXt hφXt hunitXt c)
    have hmem := novikovSingle_one_mem_novikovRing
      (smoothCenterBlowupVariety X I r hr hcodim) AXt hAXt c
    have hmon : (actualNovikovToBulk (smoothCenterBlowupVariety X I r hr hcodim) AXt hAXt
        LXt φXt eXt hφXt hunitXt).hom ⟨_, hmem⟩ =
        actualZBulkCurveMonomial (smoothCenterBlowupVariety X I r hr hcodim)
          AXt hAXt LXt φXt eXt hφXt hunitXt c := by
      exact actualNovikovToBulk_hom_single (smoothCenterBlowupVariety X I r hr hcodim)
        AXt hAXt LXt φXt eXt hφXt hunitXt c hmem
    have hyx : (((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.2.2.2.2.1).1.hom
        ((coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
          AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).2
          ((actualNovikovToBulk (smoothCenterBlowupVariety X I r hr hcodim) AXt hAXt
            LXt φXt eXt hφXt hunitXt).hom ⟨_, hmem⟩))) = x := by
      rw [hmon]
      rfl
    let y' := eTgt x
    have hy' : HEq
        (((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.2.2.2.2.1).1.hom
        ((coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
          AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
          LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).2
          ((actualNovikovToBulk (smoothCenterBlowupVariety X I r hr hcodim) AXt hAXt
            LXt φXt eXt hφXt hunitXt).hom ⟨_, hmem⟩))) y' :=
      (heq_of_eq hyx).trans
        (heq_eqToIso_toAlgEquiv (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db) _)
    have hneg : (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0 := by split <;> decide
    have hrecognize := eq_canonicalLaurentCurve_of_coefficients
      (Q := Tc.1) (degM := Tc.2.1) (wt := Tc.2.2.1) (db := db) hneg
      (blowupLaurent ℂ (r : ℤ)) Tc.2.2.2 y' κ ν
    refine hrecognize ?_
    intro q mb m k
    dsimp only
    have hpair := coefficientExtensions_blowup_novikov_coefficient X I r hr hcodim g ω
      ℓX hℓX hiX ℓXt hℓXt hiXt db AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt ⟨_, hmem⟩ y' hy' q mb m k
    rw [hpair.2, finsum_eq_single _ c]
    · simp only [TauCeti.NovikovSeries.coeff_single, Pi.single_eq_same]
      exact ⟨fun h => ite_eq_left h, fun h => ite_eq_right h⟩
    · intro δ hδ
      simp only [TauCeti.NovikovSeries.coeff_single, Pi.single_eq_of_ne hδ, ite_self]
  · let degree := (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).1.2.2.2
    have hd : degree (κXt c).val = _ := hdeg c
    rw [hval c] at hd
    let degA : ℤ := if Even (r : ℤ) then -2 else -1
    have hsdegA : (s : ℤ) * degA = -2 * ((r - 1 : ℕ) : ℤ) := by
      dsimp only [s, degA]
      rw [ramificationIndex_natCast, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      split_ifs <;> ring
    have hgrade : degree (0, ![0, -1, 1]) = -2 * ((r - 1 : ℕ) : ℤ) := by
      show 2 * degreeOnNumericalQuotient X.over.hom _ (0 : NX) +
        4 * (0 : ℤ) + 2 * (r : ℤ) * (-1) + 2 * 1 = _
      rw [map_zero, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
      ring
    have hvec : (a, (0 : Fin 3 → ℤ)) + e • ((0, ![0, -1, 1]) : NX × (Fin 3 → ℤ))
        = (a, ![0, -e, e]) := by
      apply Prod.ext
      · simp
      · funext i
        fin_cases i <;> simp
    rw [blowupTargetCompletion_deg_apply]
    refine Eq.trans ?_ hd
    change degree (a, 0) + (s : ℤ) * e * degA = degree (a, ![0, -e, e])
    rw [← hvec, map_add, map_zsmul, smul_eq_mul, hgrade, ← hsdegA]
    ring

end

end HodgeAtoms
