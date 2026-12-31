module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_grading_ofCenter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.curve_weight_ofCenter
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.curve_weight_bound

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

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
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
  (eZ' : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eZ' i) a)
  (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
    (TopCat.of (ComplexPoint Z.over))))
  (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
  (hdZ : ∀ i, db (jZ i) = eZ' i)

local notation "Tc" => blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω db

local notation "FcZ" => centerCoefficientExtensionHom X Z I eZ r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eZ' hφZ hunitZ
  db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

/-- For the Center Laurent coefficient map, the images of effective curve monomials have
bidegree (Novikov degree, zero). At each filtration cutoff, only
finitely many such classes have images outside the filtration ideal. -/
theorem centerCurveImages_finite
    {grading : ℤ × ZMod 2 → Submodule ℂ 𝔸}
    {𝒜 : ZMod 2 → Submodule ℂ 𝔸} {F : ℕ → Ideal 𝔸}
    (hG : IsActualConeBulkStructure (Tc).2.2.2
      ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))
      grading 𝒜 F) :
    let Q := fun c => (FcZ)
      (actualZBulkCurveMonomial Z AZ hAZ LZ φZ eZ' hφZ hunitZ c)
    let D := fun c => actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) c
    (∀ c, Q c ∈ grading (D c, 0)) ∧
      ∀ m, {c | Q c ∉ F m}.Finite := by
  intro Q D
  have hA := blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db
  have hw := (blowupTargetCompletion_weight_bounds (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2
  have hv := laurentCoefficientMap_curveMonomial_value_ofCenter
      X Z I eZ r hr hcodim g ω N hN ℓX hℓX ℓXt hℓXt db
      AZ hAZ LZ φZ eZ' hφZ hunitZ jZ hjZ hdZ
  have hf := isLaurentCoefficientMap_ofCenter_curve_wt_finite
      X Z I eZ r hr hcodim g ω N hN ℓX hℓX ℓXt hℓXt db
      AZ hAZ LZ φZ eZ' hφZ hunitZ jZ hjZ hdZ
  have hn : (if Even (r : ℤ) then (-2 : ℤ) else -1) < 0 := by split <;> decide
  exact finite_curveImages_of_weight_bound
    (degA := if Even (r : ℤ) then (-2 : ℤ) else -1)
    (laur := blowupLaurent ℂ (r : ℤ)) (C := (Tc).1)
    (degC := (Tc).2.1) (wt := (Tc).2.2.1) (d := db) (data := (Tc).2.2.2)
    (A := 𝔸) (I := effectiveNumericalCurveClasses Z.over.hom)
    hA hn grading 𝒜 F hG hw Q D hv hf

end

end HodgeAtoms
