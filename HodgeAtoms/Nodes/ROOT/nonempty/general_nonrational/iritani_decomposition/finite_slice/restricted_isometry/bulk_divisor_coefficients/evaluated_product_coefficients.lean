module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.word_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.bulk_correlator_coefficient
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import Other.AlgebraicTopology.Singular.CohomologyZero
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.connection_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.evaluated_product_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.tensor_coefficient_basis

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped DirectSum TensorProduct Classical BigOperators

namespace HodgeAtoms.BlowupCoefficientRings

open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution

set_option quotPrecheck false

local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

/-- Tensor-coefficient form of `evaluatedProduct_coefficients_general`: for a linear functional
`coeffLin` agreeing with `coeff n · l m`, the `tensorCoefficient` of the evaluated product
`star x y` equals the coefficient of `bulkStarFamily`. -/
theorem evaluatedProduct_coefficients_tensorCoefficient
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] [Finset.HasAntidiagonal M]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt db)
    (hwt_pos : ∀ m : M, m ≠ 0 → 0 < wt m)
    (hwt_fin : ∀ B : ℝ, {m : M | wt m < B}.Finite)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading] [SupercommutativeAlgebra A grading]
      (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (F : ℕ → Ideal A)
      (_ : IsActualConeBulkStructure data e grading 𝒜 F)
      {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
      (val : M → Λ) (_ : Function.Injective val) (_ : ∀ x y : M, val (x + y) = val x + val y)
      (enum : J ≃ {a : ℕ // 0 < a})
      (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
      (_ : φ 0 = DirectSum.of _ 0
        (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
      (𝒱 : ZMod 2 → Submodule ℂ Hℂ[Y]) [DirectSum.Decomposition 𝒱]
      (BA : (A ⊗[ℂ] Hℂ[Y]) →+ (A ⊗[ℂ] Hℂ[Y]) →+ A)
      (pair : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → ℂ)
      (c_Y : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → A)
      (a : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) →
        Multiplicative (effectiveNumericalCurveClasses Y.over.hom) →
        ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) → ℂ)
      (u : Fin (L + 1) → A)
      (h : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → ℂ)
      (v : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2} → A)
      (u' : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → A)
      (exp_v : Multiplicative (effectiveNumericalCurveClasses Y.over.hom) → A)
      (c_eval : Fin (L + 1) → Fin (L + 1) → Fin (L + 1) → A)
      (star : (A ⊗[ℂ] Hℂ[Y]) →+ (A ⊗[ℂ] Hℂ[Y]) →+ (A ⊗[ℂ] Hℂ[Y]))
      (_ :
        haveI : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
        filteredActualQuantumCoefficientSubstitution grading 𝒜 𝒱 F
          (quantumPoincareBasis Y φ).1 0 (fun j => (deg j : ℤ))
          (quantumPoincareBasis Y φ).2.2 (quantumPoincareBasis Y φ).2.1
          BA pair c_Y a u h v u' exp_v c_eval star)
      (_ : ∀ i j k d P_red,
        a i j k d P_red =
          if ∀ t, Odd (deg t.1) → P_red t ≤ 1 then
            bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d)
              (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P_red ⟨t, ht⟩ else 0)
          else 0)
      (_ : ∀ i j k d (P₁ : Fin (L + 1) →₀ ℕ), P₁ 0 = 0 →
        (∀ t, Odd (deg t) → P₁ t ≤ 1) →
        bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d) P₁ =
          bulkCorrelatorCoefficient Y (⇑φ) deg hφ i j k (Multiplicative.toAdd d)
            (fun t => if t ≠ 0 ∧ (deg t : ℤ) ≠ 2 then P₁ t else 0) *
          evenProfileCoeff (Finset.univ.filter fun t : Fin (L + 1) => t ≠ 0 ∧ (deg t : ℤ) = 2)
            (fun t => if ht : t ≠ 0 ∧ (deg t : ℤ) = 2 then pair ⟨t, ht⟩ d else 0) P₁)
      (_ : ∀ i j k d, {P_red | a i j k d P_red ≠ 0}.Finite)
      (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ),
      let coeff (n : ℕ) (w : A) (l : Λ × ℤ) (m : J →₀ ℕ) : ℂ :=
        let m' := Finsupp.domCongr enum m
        if hl : l.1 ∈ Set.range val then
          if ∃ j, Odd (db (enum j)) ∧ 1 < m j then 0 else
            (bulkKoszulSign (fun b => (db b : ℤ)) (enum ∘ (m.toMultiset.sort (· ≤ ·)).get) : ℂ) *
              laur.presentation.coefficient n l.2
                (coneBulkCoefficient data (Classical.choose hl)
                  (m'.subtypeDomain (fun b => Even (db b)),
                    m'.support.subtype (fun b => Odd (db b))) (e w))
        else 0
      let HY := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
      let eCoh : Hℂ[Y] ≃ₗ[ℂ] HY := DirectSum.congrLinearEquiv fun n =>
        (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
      let bas : Module.Basis (Fin (L + 1)) ℂ HY := (quantumPoincareBasis Y φ).1.map eCoh
      let bA := Algebra.TensorProduct.basis A (quantumPoincareBasis Y φ).1
      let fam (f : A ⊗[ℂ] Hℂ[Y]) (n : ℕ) (l : Λ × ℤ) (m : J →₀ ℕ) : HY :=
        ∑ i, coeff n (bA.repr f i) l m • bas i
      (∀ d n l m, coeff n (c_Y (Multiplicative.ofAdd d)) l m =
        if n = 0 ∧ l = exponent d ∧ m = 0 then 1 else 0) →
      (∀ i, i ≠ 0 → ∀ n, n ≠ 0 → ∀ l m, coeff n (u i) l m = 0) →
      ∀ (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
        (_ : ∀ d, character d = Complex.exp (∑ l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2},
          pair l (Multiplicative.ofAdd d) * coeff 0 (u l.1) 0 0))
        (B : HY ≃ₗ[ℂ] Module.Dual ℂ HY)
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List HY → Module.Dual ℂ HY)
        (_ : OrdinaryFundamentalSolutionInputs Y B cor)
        (τ : Λ × ℤ → (J →₀ ℕ) → HY)
        (_ : ∀ i, i ≠ 0 → ∀ l m, bas.repr (τ l m) i =
          coeff 0 (u i) l m - if deg i = 2 ∧ l = 0 ∧ m = 0 then coeff 0 (u i) 0 0 else 0)
        (t : ℤ) (x y : A ⊗[ℂ] Hℂ[Y])
        (_ : ∀ i, bA.repr x i ∈ 𝒜 ((t : ZMod 2) + (deg i : ZMod 2)))
        (_ : ∀ n l m, n ≠ 0 → fam x n l m = 0)
        (v_poly : Λ × ℤ → (J →₀ ℕ) → Polynomial HY)
        (_ : ∀ l m n, (v_poly l m).coeff n = fam y n l m)
        (l : Λ × ℤ) (m : J →₀ ℕ) (n : ℕ), (∀ j, Odd (db (enum j)) → m j ≤ 1) →
        (∃ S_d : Finset (effectiveNumericalCurveClasses Y.structureMap),
          ∀ (d : effectiveNumericalCurveClasses Y.structureMap) (i j k' : Fin (L + 1)) (n' : ℕ)
            (ψ φ' : (Λ × ℤ) × (J →₀ ℕ)) (P₁ : Fin (L + 1) →₀ ℕ) (Λ₁ : List ((Λ × ℤ) × (J →₀ ℕ))),
            P₁ 0 = 0 →
            (∀ r, Odd (deg r) → P₁ r ≤ 1) →
            (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
            (exponent d, (0 : J →₀ ℕ)) + ψ + φ' + Λ₁.sum = (l, m) →
            a i j k' (Multiplicative.ofAdd d) (fun r => P₁ r.1) ≠ 0 →
            coeff n' (bA.repr y j) ψ.1 ψ.2 ≠ 0 →
            coeff 0 (bA.repr x i) φ'.1 φ'.2 ≠ 0 →
            ((Λ₁.zip (P₁.toMultiset.sort (· ≤ ·))).map fun p => bas.repr (τ p.1.1 p.1.2) p.2).prod ≠ 0 →
            d ∈ S_d) →
        ∀ (coeffLin : ℕ → (Λ × ℤ) → (J →₀ ℕ) → A →ₗ[ℂ] ℂ),
          (∀ n' l' m' w, coeffLin n' l' m' w = coeff n' w l' m') →
        tensorCoefficient eCoh.toLinearMap (coeffLin n l m)
            ((TensorProduct.comm ℂ Hℂ[Y] A).symm (star x y)) =
          (bulkStarFamily Y (fun a : J => 2 - (db (enum a) : ℤ)) exponent character bas deg B cor τ t
            (fun l' m' => tensorCoefficient eCoh.toLinearMap (coeffLin 0 l' m')
              ((TensorProduct.comm ℂ Hℂ[Y] A).symm x)) v_poly l m).coeff n := by
  let := laur.commRing
  let := laur.algebra
  intro e grading _ _ 𝒜 _ F hstruct Λ J _ _ val hval hvadd enum Y L φ deg hφ hunit 𝒱 _ BA pair
    c_Y a u h v u' exp_v c_eval star hfil ha_def hdiv_eq hred_fin exponent
  have : FiniteDimensional ℂ Hℂ[Y] := Module.Finite.of_basis (quantumPoincareBasis Y φ).1
  intro coeff HY eCoh bas bA fam hexp hu_zfree character hchar B cor hIn τ hτ
    t x y hx_par hx_zfree v_poly hv_poly l m n hm hSd coeffLin hcoeffLin
  let xfam : (Λ × ℤ) → (J →₀ ℕ) → HY := fun l' m' =>
    tensorCoefficient eCoh.toLinearMap (coeffLin 0 l' m')
      ((TensorProduct.comm ℂ Hℂ[Y] A).symm x)
  have hxfam : fam x 0 = xfam := by
    funext l' m'
    dsimp only [xfam]
    rw [HodgeAtoms.tensorCoefficient_comm_basis (b := (quantumPoincareBasis Y φ).1)
      (e := eCoh.toLinearMap) (c := coeffLin 0 l' m') (f := x)]
    simp only [fam, bas, bA, Module.Basis.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoeffLin 0 l' m']
    rfl
  have hgen : fam (star x y) n l m =
      (bulkStarFamily Y (fun a : J => 2 - (db (enum a) : ℤ)) exponent character bas deg B cor τ t
        (fam x 0) v_poly l m).coeff n := by
    apply evaluatedProduct_coefficients_general (hdu := hdu) (laur := laur) (data := data)
      (hwt_pos := hwt_pos) (hwt_fin := hwt_fin) (e := e) (grading := grading)
      (𝒜 := 𝒜) (F := F) (val := val) (enum := enum) (Y := Y) (φ := φ) (deg := deg)
      (𝒱 := 𝒱) (BA := BA) (pair := pair) (c_Y := c_Y) (a := a) (u := u) (h := h)
      (v := v) (u' := u') (exp_v := exp_v) (c_eval := c_eval) (star := star)
      (exponent := exponent) (character := character) (B := B) (cor := cor) (τ := τ)
      (t := t) (x := x) (y := y) (v_poly := v_poly) (l := l) (m := m) (n := n) <;>
      assumption
  have hbridge : tensorCoefficient eCoh.toLinearMap (coeffLin n l m)
      ((TensorProduct.comm ℂ Hℂ[Y] A).symm (star x y)) = fam (star x y) n l m := by
    rw [HodgeAtoms.tensorCoefficient_comm_basis (b := (quantumPoincareBasis Y φ).1)
      (e := eCoh.toLinearMap) (c := coeffLin n l m) (f := star x y)]
    simp only [fam, bas, bA, Module.Basis.map_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hcoeffLin n l m]
    rfl
  have hgoal : (bulkStarFamily Y (fun a : J => 2 - (db (enum a) : ℤ)) exponent character bas deg B cor τ t
        xfam v_poly l m).coeff n =
      (bulkStarFamily Y (fun a : J => 2 - (db (enum a) : ℤ)) exponent character bas deg B cor τ t
        (fam x 0) v_poly l m).coeff n := by
    rw [hxfam]
  rw [hgoal]
  exact hbridge.trans hgen

end HodgeAtoms.BlowupCoefficientRings
