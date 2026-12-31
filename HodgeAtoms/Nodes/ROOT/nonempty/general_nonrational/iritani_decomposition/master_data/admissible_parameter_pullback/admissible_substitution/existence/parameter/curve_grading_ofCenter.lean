module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_monomial.graded
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_degree_correction

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.target_weight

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
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

attribute [local irreducible] actualZBulkSeriesRing equivariantCurveLattice oneCycleGroup
attribute [local irreducible] blowupLatticeCoefficientRings blowupCoefficientRings
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] centerCoefficientExtensionHom centerLaurentSeriesSubstitutionSpec
attribute [local irreducible] degreewiseCompletionCanonicalMap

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

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

local notation "Tc" => (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω db)
set_option linter.unusedSectionVars false in
/-- The `Y = Z` case of `laurentCoefficientMap_curveMonomial_value`. -/
theorem laurentCoefficientMap_curveMonomial_value_ofCenter
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ
      (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Z.over))))
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hd : ∀ i, db (j i) = e i)
    (c : effectiveNumericalCurveClasses Z.over.hom) :
    letI : CommRing (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.1
    letI : Algebra ℂ (blowupLaurent ℂ (r : ℤ)).1 := (blowupLaurent ℂ (r : ℤ)).2.2.1
    letI : Semiring (AddMonoidAlgebra ℂ Tc.1) := inferInstance
    letI : Algebra ℂ (AddMonoidAlgebra ℂ Tc.1) := inferInstance
    letI : Ring (TensorProduct ℂ ((blowupLaurent ℂ (r : ℤ)).1)
      (AddMonoidAlgebra ℂ Tc.1)) := inferInstance
    letI : Algebra ℂ (TensorProduct ℂ ((blowupLaurent ℂ (r : ℤ)).1)
      (AddMonoidAlgebra ℂ Tc.1)) := inferInstance
    let eTgt : 𝔸 ≃ₐ[ℂ] coneBulkCompletedAlgebra Tc.2.2.2 :=
      ((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B))
        (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))

    ∃ (k : Tc.1) (n : ℤ),
      (centerCoefficientExtensionHom X Z I eZ r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ L φ e hφ hunit
        db j hj hd ℓX hℓX ℓXt hℓXt)
        (actualZBulkCurveMonomial Z AZ hAZ L φ e hφ hunit c) =
        eTgt.symm (degreewiseCompletionCanonicalMap Tc.2.2.2.quotData
          (((blowupLaurent ℂ (r : ℤ)).presentation.polynomialMap (LaurentPolynomial.T n)
              ⊗ₜ[ℂ] AddMonoidAlgebra.single k (1 : ℂ)) ⊗ₜ[ℂ] 1)) ∧
      Tc.2.1 k + n * (if Even (r : ℤ) then (-2 : ℤ) else -1) =
        actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) c := by
  classical
  let MZ := effectiveNumericalCurveClasses Z.over.hom
  let ρ := (degreeOnNumericalQuotient Z.over.hom
    ((FiniteLocallyFreeSheaf.determinant Z.scheme r).obj N)).comp MZ.subtype
  let ν : MZ →+ ℤ := (if Even (r : ℤ) then (1 : ℤ) else 2) • ρ
  let degA : ℤ := if Even (r : ℤ) then -2 else -1
  let latZ := equivariantCurveLattice (K := ℂ) (R := ℂ) X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g
  obtain ⟨π, laurZ, wt, hwtZ, hlaurZ, hample, hπ, hscale, hspec⟩ :=
    centerCoefficientExtensionHom_spec X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ L φ e hφ hunit
      db j hj hd ℓX hℓX ℓXt hℓXt
  have hl : laurZ = blowupLaurent ℂ (r : ℤ) := hlaurZ
  subst hl
  have hwt : wt = Tc.2.2.1 :=
    blowupTargetWeight_eq_of_ample (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω db wt hample
  subst wt
  let Fz : actualZBulkSeriesRing Z AZ hAZ L φ e hφ hunit →+* 𝔸 :=
    centerCoefficientExtensionHom X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ L φ e hφ hunit
      db j hj hd ℓX hℓX ℓXt hℓXt
  have hc := centerDegreeCorrection X Z I eZ r hr hcodim
    (standardProjectiveLineScalingAction Base) g N hN c
  have ha : Tc.2.1 (π c) + ν c * degA =
      actualNovikovGrading Z.over (TopologicalSpace.dim Z.over.left) c :=
    (congrArg (fun z => latZ.1.2.2.2 z + ν c * degA) (hπ c)).trans hc
  have hspec' : centerLaurentSeriesSubstitutionSpec Z AZ hAZ L φ e hφ hunit db j hj hd
      Tc.1 Tc.2.1 Tc.2.2.1 degA (blowupLaurent ℂ (r : ℤ)) Tc.2.2.2 π ν 𝔸 Fz :=
    hspec
  have hval := centerSubstitution_gradedMonomial Z AZ hAZ L φ e hφ hunit db j hj hd
    Tc.1 Tc.2.1 Tc.2.2.1 degA (blowupLaurent ℂ (r : ℤ)) Tc.2.2.2 π ν 𝔸 Fz hspec'
    (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db) c _ ha
  exact hval

end

end HodgeAtoms
