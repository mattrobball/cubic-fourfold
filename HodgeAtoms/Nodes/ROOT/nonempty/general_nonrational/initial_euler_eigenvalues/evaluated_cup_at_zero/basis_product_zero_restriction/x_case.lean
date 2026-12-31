module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_curve_monomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkZeroRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.coefficient_extensions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.cone_restriction_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.curve_monomial.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.rings_restriction.cone_form

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped BigOperators Classical TensorProduct

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
  (AmpleRealDivisorClass)

local notation "Base" => Spec (CommRingCat.of ℂ)

set_option quotPrecheck false in
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I

set_option cleanup.letToHave false in
/-- At `Q = b = 0` the coefficient extension of the original variety kills every Novikov monomial
of a nonzero curve class. -/
theorem restrict_coefficientExtensions_curveMonomial
    (X : SmoothProjectiveComplexVariety)
    (I : X.over.left.IdealSheafData) [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I)
    (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
    (ℓX : coefficientLatticeType X →+ ℝ)
    (hℓX : ∀ x ∈ coefficientConeX X I r hr hcodim g, x ≠ 0 → 0 < ℓX x)
    (hiX : coefficientInteriorDual (coefficientConeX X I r hr hcodim g) ℓX)
    (ℓXt : coefficientLatticeType X →+ ℝ)
    (hℓXt : ∀ x ∈ coefficientConeXt X I r hr hcodim g, x ≠ 0 → 0 < ℓXt x)
    (hiXt : coefficientInteriorDual (coefficientConeXt X I r hr hcodim g) ℓXt)
    (d : {a : ℕ // 0 < a} → ℕ)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (smoothCenterBlowupVariety X I r hr hcodim).scheme)
    (hAXt : IsAmple (smoothCenterBlowupVariety X I r hr hcodim).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : Function.Injective jX)
    (hdegreeX : ∀ i, d (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of
        (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (smoothCenterBlowupVariety X I r hr hcodim).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : Function.Injective jXt)
    (hdegreeXt : ∀ i, d (jXt i) = eXt i)
    (c : effectiveNumericalCurveClasses X.over.hom) (hc : c ≠ 0) :
    coneBulkZeroRestriction
      (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω d).2.2.2
      ((eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
          (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d)).toAlgEquiv
        ((blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
            (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d).2.2.2.2.2.2.1.1.hom
          ((coefficientExtensions X I r hr hcodim g ω
    ℓX hℓX hiX ℓXt hℓXt hiXt d AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).1
            (actualZBulkCurveMonomial X AX hAX LX φX eX hφX hunitX c)))) = 0 := by
  classical
  letI : IsIntegral I.blowUp := (smoothCenterBlowupVariety X I r hr hcodim).isIntegral
  have nonnegX (x : coefficientConeX X I r hr hcodim g) :
      0 ≤ (ℓX.comp (coefficientConeX X I r hr hcodim g).subtype) x :=
    coefficientWeightNonneg hℓX x
  have nonnegXt (x : coefficientConeXt X I r hr hcodim g) :
      0 ≤ (ℓXt.comp (coefficientConeXt X I r hr hcodim g).subtype) x :=
    coefficientWeightNonneg hℓXt x
  let data := kirwanBulkCoefficientData X I r hr hcodim g ω
    ℓX hℓX hiX ℓXt hℓXt hiXt d nonnegX nonnegXt
  obtain ⟨injX, -, degreeX, -, finiteX, -, rings, κval, -⟩ := data.choose_spec.choose_spec
  have hspec := (novikovBulkSubstitution_exists X AX hAX LX φX eX hφX hunitX d
      jX hjX hdegreeX (coefficientConeX X I r hr hcodim g)
      ((coefficientCurveLattice X I r hr hcodim g).1.2.2.2.comp
        (coefficientConeX X I r hr hcodim g).subtype)
      (ℓX.comp (coefficientConeX X I r hr hcodim g).subtype) nonnegX data.choose injX finiteX
      degreeX (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
        (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d).2.1 rings.1).exists
  have key : (coefficientExtensions X I r hr hcodim g ω
    ℓX hℓX hiX ℓXt hℓXt hiXt d AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt).1 = hspec.choose :=
    coefficientExtensions_fst_eq X I r hr hcodim g ω
    ℓX hℓX hiX ℓXt hℓXt hiXt d AX hAX AXt hAXt
    LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt
  rw [key]
  refine restrict_blowupCoefficientRings_embedX_of_eq X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt d
    (coefficientConeX X I r hr hcodim g) rfl _ rfl _ rfl nonnegX _ _ _ _ rfl _
    (rings.1.symm.trans (ConeBulkCompletionPackage.algebra_eq _)) (fun w n => ?_)
  obtain ⟨s, hs⟩ := hspec.choose_spec (actualZBulkCurveMonomial X AX hAX LX φX eX hφX hunitX c)
    w n
  have h9 := hs s (Finset.Subset.refl s)
  beta_reduce at h9
  refine ⟨_, fun c' hc' => ?_, by
    rw [eqToIso_algEquiv_apply]
    with_reducible exact h9⟩
  dsimp only
  rw [map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [map_smul]
  by_cases hm : m.1.2 = c
  · refine smul_eq_zero_of_right _ ?_
    rw [Units.smul_def, map_zsmul]
    refine smul_eq_zero_of_right _ ?_
    have hne : data.choose m.1.2 ≠ c' := by
      intro h
      have h1 : c'.1 = (m.1.2.1, 0) := by
        rw [← h]
        exact κval m.1.2
      have h2 := congrArg Prod.fst hc'
      rw [h1] at h2
      have h3 : m.1.2.1 = 0 := h2
      exact hc (Subtype.ext (by rw [← hm]; exact h3))
    have h0 : (AddMonoidAlgebra.single (data.choose m.1.2) (1 : ℂ)).coeff c' = 0 := by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm]
    simp only [Module.Basis.tensorProduct_apply, AddMonoidAlgebra.basis_apply]
    rw [coneTensorCoefficient_tmul]
    exact smul_eq_zero_of_right _ (by rw [h0, zero_smul])
  · refine smul_eq_zero_of_left ?_ _
    split_ifs with hI
    · exact actualZBulkCurveMonomial_coefficient X AX hAX LX φX eX hφX hunitX c _ _ _ hI _ rfl
        m.1.2 hm
    · rfl

end HodgeAtoms
