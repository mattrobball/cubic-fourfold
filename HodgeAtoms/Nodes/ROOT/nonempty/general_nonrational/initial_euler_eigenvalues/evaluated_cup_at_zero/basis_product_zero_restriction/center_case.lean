module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.center_spec_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.center_curve_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.target_weight.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

set_option quotPrecheck false
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

-- Unfolding the completed ring to compare two copies of its operations takes minutes.
attribute [local irreducible] AlgCat.instRingObjForgetAlgHomCarrier
  BlowupCoefficientRings.coneBulkZeroRestriction BlowupCoefficientRings.blowupTargetCompletion
  centerCoefficientExtensionHom

/-- At `Q = b = 0` the center coefficient substitution kills every Novikov monomial of a nonzero
center curve class, the restriction being taken in any completion package equal to the target. -/
theorem restrict_centerCoefficientExtensionHom_curveMonomial_of_eq
    (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X.over I model)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hd : ∀ i, d (j i) = e i)
    (φX : ((oneCycleGroup X.over.left ⧸
      (⨅ M : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom M).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hφX : ∀ x ∈ (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g).2.1.2.1,
      x ≠ 0 → 0 < φX x)
    (φXt : ((oneCycleGroup X.over.left ⧸
      (⨅ M : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom M).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hφXt : ∀ x ∈ (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g).2.1.2.2,
      x ≠ 0 → 0 < φXt x)
    (c : effectiveNumericalCurveClasses Z.over.hom) (hc : c ≠ 0) :
    ∀ tc, blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim model g ω d = tc →
      ∀ heq : (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim model g ω
          φX hφX φXt hφXt d).2.2.2.1 = coneBulkCompletedAlgebra tc.2.2.2,
        coneBulkZeroRestriction tc.2.2.2 ((eqToIso heq).toAlgEquiv
          (centerCoefficientExtensionHom X Z I eZ r hr hcodim model g ω N hN AZ hAZ L φ e hφ hunit
            d j hj hd φX hφX φXt hφXt
            (actualZBulkCurveMonomial Z AZ hAZ L φ e hφ hunit c))) = 0 := by
  classical
  obtain ⟨π, laur, wt, hwt, hlaur, hample, hπ, -, hspec⟩ :=
    centerCoefficientExtensionHom_spec X Z I eZ r hr hcodim model g ω N hN AZ hAZ L φ e hφ hunit
      d j hj hd φX hφX φXt hφXt
  have hπc : π c ≠ 0 := by
    intro h0
    have h1 := hπ c
    rw [h0] at h1
    have h2 := congrArg Prod.fst h1
    let i : Z.scheme ⟶ X.scheme := eZ.hom.left ≫ I.subschemeι
    letI : IsClosedImmersion i := by dsimp only [i]; infer_instance
    have hi : i ≫ X.structureMap = Z.structureMap := by
      rw [Category.assoc]
      exact Over.w eZ.hom
    exact numericalInclusionPushforward_ne_zero i hi c hc (Subtype.ext h2.symm)
  have hl : laur = blowupLaurent ℂ (r : ℤ) := hlaur
  subst hl
  have key := fun tc htc =>
    centerLaurentSeriesSubstitutionSpec_zeroRestriction_family (M := fun QW : AddSubmonoid _ => QW)
      Z AZ hAZ L φ e hφ
      hunit d j hj hd (blowupLaurent ℂ (r : ℤ)) tc htc hspec c hπc
  have htc := blowupTargetCompletion_eq_of_ampleWeight X.over I r hr hcodim model g ω d wt hwt
    hample
  intro tc htc' heq
  exact key tc (htc'.symm.trans htc) heq

/-- At `Q = b = 0` the center coefficient substitution kills every Novikov monomial of a nonzero
center curve class. -/
theorem restrict_centerCoefficientExtensionHom_curveMonomial
    (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X.over I model)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (e : Fin (L + 1) → ℕ) (hφ : ∀ i, ∃ a, φ i = DirectSum.of _ (e i) a)
    (hunit : φ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (d : {a : ℕ // 0 < a} → ℕ)
    (j : Fin (L + 1) → {a : ℕ // 0 < a}) (hj : Function.Injective j)
    (hd : ∀ i, d (j i) = e i)
    (φX : ((oneCycleGroup X.over.left ⧸
      (⨅ M : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom M).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hφX : ∀ x ∈ (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g).2.1.2.1,
      x ≠ 0 → 0 < φX x)
    (φXt : ((oneCycleGroup X.over.left ⧸
      (⨅ M : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom M).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hφXt : ∀ x ∈ (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g).2.1.2.2,
      x ≠ 0 → 0 < φXt x)
    (c : effectiveNumericalCurveClasses Z.over.hom) (hc : c ≠ 0) :
    coneBulkZeroRestriction
      (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim model g ω d).2.2.2
      ((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim model g ω
          φX hφX φXt hφXt d)).toAlgEquiv
        (centerCoefficientExtensionHom X Z I eZ r hr hcodim model g ω N hN AZ hAZ L φ e hφ hunit
          d j hj hd φX hφX φXt hφXt
          (actualZBulkCurveMonomial Z AZ hAZ L φ e hφ hunit c))) = 0 := by
  have H := restrict_centerCoefficientExtensionHom_curveMonomial_of_eq X Z I eZ r hr hcodim model g ω
    N hN AZ hAZ L φ e hφ hunit d j hj hd φX hφX φXt hφXt c hc
  exact H _ rfl _

end HodgeAtoms
