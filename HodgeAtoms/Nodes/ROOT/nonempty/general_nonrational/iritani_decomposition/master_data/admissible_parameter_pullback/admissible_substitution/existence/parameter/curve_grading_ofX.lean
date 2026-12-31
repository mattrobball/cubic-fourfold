module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_homogeneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial.novikov_to_bulk_single.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.substitution_euler_curve_monomial_zfree_novikov_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.base_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.first_substitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.coefficient_extension_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_substitution_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.coordinates.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.lambda_directions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_monomial.canonical_of_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.blowup_target_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk.api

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
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

attribute [local irreducible] actualZBulkSeriesRing equivariantCurveLattice oneCycleGroup
attribute [local irreducible] blowupCoefficientRings coefficientExtensions
attribute [local irreducible] Scheme.IdealSheafData.blowUp smoothCenterBlowupVariety
attribute [local irreducible] degreewiseCompletionCanonicalMap coneBulkCoefficient
attribute [local irreducible] blowupTargetCompletion blowupLaurent novikovRing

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

local notation "Rings" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)

local notation "Tc" => (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω db)
-- Elaborate the canonical tensor over an arbitrary cone, so the ring and
-- algebra instances agree with the coefficient criterion.
local notation "canonicalTerm" =>
  (fun {degA : ℤ} (L : LaurentGradedCompletionData ℂ 2 degA)
      {M : Type} [AddCommMonoid M] (Q : AddSubmonoid M)
      (degM : Q →+ ℤ) (wt : Q →+ ℝ) (d : {a : ℕ // 0 < a} → ℕ) =>
    letI : CommRing L.carrier := L.commRing
    letI : Algebra ℂ L.carrier := L.algebra
    fun (data : ConeBulkCompletionData ℂ L.carrier L.grading Q degM wt d)
        (a : Q) (n : ℤ) =>
      degreewiseCompletionCanonicalMap data.quotData
        ((L.presentation.polynomialMap (LaurentPolynomial.T n) ⊗ₜ[ℂ]
          AddMonoidAlgebra.single a (1 : ℂ)) ⊗ₜ[ℂ] 1))

/-- The `Y = X` case of `laurentCoefficientMap_curveMonomial_value`. -/
theorem laurentCoefficientMap_curveMonomial_value_ofX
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

    (c : effectiveNumericalCurveClasses X.over.hom) :
    letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
    letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
    let eTgt : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra Tc.2.2.2 :=
      ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))

    ∃ (k : Tc.1) (n : ℤ),
      (((((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
            (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.2.2.2.1).1.hom).toRingHom.comp
          (coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
            AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
            LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).1)
        (actualZBulkCurveMonomial X AX hAX LX φX eX hφX hunitX c)) =
        eTgt.symm (canonicalTerm (blowupLaurent ℂ (r : ℤ))
          Tc.1 Tc.2.1 Tc.2.2.1 db Tc.2.2.2 k n) ∧
      Tc.2.1 k + n * (if Even (r : ℤ) then (-2 : ℤ) else -1) =
        actualNovikovGrading X.over (TopologicalSpace.dim X.over.left) c := by
  classical
  let : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  let : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  have nonneg (x : coefficientConeX X I r hr hcodim g) :
      0 ≤ (ℓX.comp (coefficientConeX X I r hr hcodim g).subtype) x :=
    coefficientWeightNonneg hℓX x
  refine (coefficientExtensions_fst_exists_substitution X I r hr hcodim g ω ℓX hℓX hiX
    ℓXt hℓXt hiXt db AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
    LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt nonneg).elim fun κ h => h.elim fun _ h =>
      h.elim fun _ h => h.elim fun hdeg h => h.elim fun _ h => ?_
  -- The curve projection fixes zero auxiliary coordinates for every positive index.
  have hβ : (c.val, (0 : Fin 3 → ℤ)) ∈ Tc.1 := by
    rw [blowupTargetCompletion_monoid]
    let NX := oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)
    let lat := equivariantCurveLattice (K := ℂ) (R := ℂ) X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g
    let QW : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.1
    let CX : AddSubmonoid (NX × (Fin 3 → ℤ)) := lat.2.1.2.1
    have hcon := equivariantCurveLattice_cones (K := ℂ) (R := ℂ) X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g
    have hCX : CX = QW ⊔ AddSubmonoid.closure {(0, ![1, 0, -1])} ⊔
        AddSubmonoid.closure {(0, ![0, -1, 1])} := by
      simpa only [CX, QW, lat] using hcon.1
    have : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom) := by
      have hfst : IsProper (fst X.over Pline).left := by
        change IsProper (Limits.pullback.fst X.over.hom (ProjectiveSpace.toBase (Fin 2) Base))
        infer_instance
      have hXP1 : IsProper (X.over ⊗ Pline).hom := by
        rw [← Over.w (fst X.over Pline)]
        infer_instance
      have hπ : IsProper (masterBlowupCentre X.over I).blowUpπ := by
        have := LocallyOfFiniteType.isLocallyNoetherian (X.over ⊗ Pline).hom
        exact Scheme.IdealSheafData.blowUp.isProper_π _
      infer_instance
    have hmapQW : QW = (effectiveNumericalCurveClasses
        ((masterBlowupCentre X.over I).blowUpπ ≫ (X.over ⊗ Pline).hom)).map lat.1.2.1 := by
      simpa only [QW, lat] using
        (equivariantCurveLattice_coordinates (K := ℂ) (R := ℂ) X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g).2
    have hQW_coord2 : ∀ q ∈ QW, q.2 2 = 0 := by
      intro q hq
      rw [hmapQW] at hq
      obtain ⟨δ, -, rfl⟩ := AddSubmonoid.mem_map.mp hq
      exact (equivariantCurveLattice_lambda_directions (K := ℂ) (R := ℂ) X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g).2 δ
    have hmemQW : (0, ![1, -1, 0]) ∈ QW ∧ (0, ![0, 1, 0]) ∈ QW :=
      blowupFiberClasses_mem_qW (K := ℂ) (R := ℂ) X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g
    have hm : (c.val, (0 : Fin 3 → ℤ)) ∈ CX := by
      rw [← h.1 c]
      exact (κ c).property
    rw [hCX] at hm
    have hproj := (blowupSubstitutionProperties (A := NX) 1 (by decide) QW hQW_coord2
      hmemQW.1 hmemQW.2).2.1 _ hm
    rw [(blowupSubstitutionCoordinates_base NX 1 c.val).1] at hproj
    exact hproj
  let β : Tc.1 := ⟨(c.val, 0), hβ⟩
  refine ⟨β, 0, ?_, ?_⟩
  · let eTgt : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra Tc.2.2.2 :=
      ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))
    let E := (coefficientExtensions X I r hr hcodim g ω ℓX hℓX hiX ℓXt hℓXt hiXt db
      AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).1
    let x := ((Rings.2.2.2.2.2.2.1.1.hom).toRingHom.comp E)
      (actualZBulkCurveMonomial X AX hAX LX φX eX hφX hunitX c)
    have hmem := novikovSingle_one_mem_novikovRing X AX hAX c
    have hmon : (actualNovikovToBulk X AX hAX LX φX eX hφX hunitX).hom ⟨_, hmem⟩ =
        actualZBulkCurveMonomial X AX hAX LX φX eX hφX hunitX c :=
      actualNovikovToBulk_hom_single X AX hAX LX φX eX hφX hunitX c hmem
    have hy : HEq (Rings.2.2.2.2.2.2.1.1.hom
        (E ((actualNovikovToBulk X AX hAX LX φX eX hφX hunitX).hom ⟨_, hmem⟩))) (eTgt x) := by
      rw [hmon]
      exact heq_eqToIso_toAlgEquiv (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db) x
    apply eTgt.eq_symm_apply.mpr
    have hneg : (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0 := by
      split <;> omega
    have hrecognize := eq_canonicalLaurentCurve_of_coefficients
      (Q := Tc.1) (degM := Tc.2.1) (wt := Tc.2.2.1) (db := db)
      hneg (blowupLaurent ℂ (r : ℤ)) Tc.2.2.2 (eTgt x) β 0
    refine hrecognize ?_
    intro q mb m k
    dsimp only
    have hpair := coefficientExtensions_base_novikov_coefficient X I r hr hcodim g ω
      ℓX hℓX hiX ℓXt hℓXt hiXt db AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt ⟨_, hmem⟩ (eTgt x) hy q mb m k
    -- Only the original curve contributes to the coefficient sum.
    rw [hpair.2, finsum_eq_single _ c]
    · simp only [TauCeti.NovikovSeries.coeff_single, Pi.single_eq_same]
      exact ⟨fun hp => ite_eq_left hp, fun hp => ite_eq_right hp⟩
    · intro δ hδ
      simp only [TauCeti.NovikovSeries.coeff_single, Pi.single_eq_of_ne hδ, ite_self]
  · rw [zero_mul, add_zero, blowupTargetCompletion_deg_apply]
    exact (congrArg (coefficientCurveLattice X I r hr hcodim g).1.2.2.2
      (h.1 c).symm).trans (hdeg c)

end

end HodgeAtoms
