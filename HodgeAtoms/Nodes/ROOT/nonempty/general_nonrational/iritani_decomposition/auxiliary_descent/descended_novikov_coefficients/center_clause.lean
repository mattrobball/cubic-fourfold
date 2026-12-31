module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.actual_novikov_to_bulk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import Mathlib.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.center_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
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
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- The stride of the center variable clears the denominator `r - 1`. -/
theorem sub_one_mul_ramificationStride (r : ℕ) (hr : 2 ≤ r) (hr' : (2 : ℤ) ≤ r) (a : ℤ) :
    ((r : ℤ) - 1) *
        ((ramificationIndex (r : ℤ) hr' : ℤ) / ((r - 1 : ℕ) : ℤ) * a) =
      (ramificationIndex (r : ℤ) hr' : ℤ) * a := by
  have h1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
  have hdvd : ((r : ℤ) - 1) ∣ (ramificationIndex (r : ℤ) hr' : ℤ) := by
    rw [ramificationIndex_natCast]
    split_ifs
    exacts [dvd_rfl, dvd_mul_left _ _]
  rw [h1, ← mul_assoc, Int.mul_ediv_cancel' hdvd]

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
  (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (db : {a : ℕ // 0 < a} → ℕ)
  (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
  (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
    Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
  (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
  (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
    (TopCat.of (ComplexPoint Z.over))))
  (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
  (hdZ : ∀ i, db (jZ i) = eC i)

set_option cleanup.letToHave false in
include hN in
/-- One target coefficient of the image of a center Novikov series under the center coefficient
extension is the sum of the coefficients of the series over all curve classes of the center
with that pushforward and that power of the Laurent variable. -/
theorem centerCoefficientExtensionHom_novikov_coefficient
    (push : effectiveNumericalCurveClasses Z.over.hom →
      (oneCycleGroup X.over.left ⧸
        (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)))
    (lau : effectiveNumericalCurveClasses Z.over.hom → ℤ)
    [IsProper (eZ.hom.left ≫ I.subschemeι)]
    (hbase : (eZ.hom.left ≫ I.subschemeι) ≫ X.over.hom = Z.over.hom)
    (hpush : ∀ δ : effectiveNumericalCurveClasses Z.over.hom,
      properNumericalCurvePushforward (eZ.hom.left ≫ I.subschemeι) hbase δ.1 = push δ)
    (hlau : ∀ δ : effectiveNumericalCurveClasses Z.over.hom,
      ((r : ℤ) - 1) * lau δ =
        (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) *
          degreeOnNumericalQuotient Z.over.hom
            ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N) δ.1)
    (f : novikovRing ℂ Z.over (TopologicalSpace.dim Z.over.left) AZ hAZ)
    (T : Σ (Q : AddSubmonoid ((oneCycleGroup X.over.left ⧸
        (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ)))
      (degQ : Q →+ ℤ) (eQ : Q →+ ℝ),
      @ConeBulkCompletionData ℂ inferInstance (blowupLaurent ℂ (r : ℤ)).1
        (blowupLaurent ℂ (r : ℤ)).2.1 (blowupLaurent ℂ (r : ℤ)).2.2.1
        (blowupLaurent ℂ (r : ℤ)).2.2.2.1 Q inferInstance degQ eQ db)
    (hT : blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db = T)
    (y : _)
    (hy : HEq (centerCoefficientExtensionHom X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt
      ((actualNovikovToBulk Z AZ hAZ LZ φZ eC hφZ hunitZ).hom f)) y)
    (c : T.1)
    (mb : ({k : {a : ℕ // 0 < a} // Even (db k)} →₀ ℕ) ×
      Finset {k : {a : ℕ // 0 < a} // Odd (db k)}) (m : ℕ) (k : ℤ) :
    letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
    letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
    (Function.support fun δ : effectiveNumericalCurveClasses Z.over.hom =>
        if c.val = (push δ, 0) ∧ mb = (0, ∅) ∧ m = 0 ∧ k = lau δ then f.val.coeff δ
        else 0).Finite ∧
      (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 m k (coneBulkCoefficient T.2.2.2 c mb y) =
        ∑ᶠ δ : effectiveNumericalCurveClasses Z.over.hom,
          if c.val = (push δ, 0) ∧ mb = (0, ∅) ∧ m = 0 ∧ k = lau δ then f.val.coeff δ else 0 := by
  classical
  let : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
  let : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
  refine (centerCoefficientExtensionHom_spec X Z I eZ r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ db jZ hjZ
    hdZ ℓX hℓX ℓXt hℓXt).elim fun π h => h.elim fun laur h => h.elim fun wt h =>
    h.elim fun hwt h => ?_
  have hlaur : laur = blowupLaurent ℂ (r : ℤ) :=
    h.1.trans (blowupLaurent_eq_laurentGradedCompletion ℂ (r : ℤ) _ _).symm
  have hample := h.2.1
  have hπ := h.2.2.1
  have hν := h.2.2.2.1
  have hspec := h.2.2.2.2
  clear h
  subst hlaur
  have htc := blowupTargetCompletion_eq_of_isBlowupAmpleCurveWeight ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db wt hwt hample
  have hr0 : (r : ℤ) - 1 ≠ 0 := by omega
  have h1 : ∀ δ : effectiveNumericalCurveClasses Z.over.hom, (π δ).1 = (push δ, 0) := fun δ =>
    (hπ δ).trans (congrArg (fun x => (x, (0 : Fin 3 → ℤ)))
      ((numericalInclusionPushforward_coe _ _ δ).trans (hpush δ)))
  have h2 := fun δ : effectiveNumericalCurveClasses Z.over.hom =>
    mul_left_cancel₀ hr0 ((hν δ).trans (hlau δ).symm)
  exact centerSubstitution_pushforward_coefficient_of_sigma Z AZ hAZ LZ φZ eC hφZ hunitZ
    db jZ hjZ hdZ (oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker))
    _ _ _ _ _ _ π _ _ _ hspec push h1 lau h2 f T (hT.symm.trans htc) y hy c mb m k

end

end HodgeAtoms
