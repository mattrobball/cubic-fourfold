module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.homogeneous_repr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.point_elements
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.point_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.quantum_poincare_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.correlator_facts

/-!
A point of the cohomology of a smooth projective variety, given by homogeneous coefficients on the
exponents of the completed cone-bulk ring, together with the quantum product at this point.
-/

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped BigOperators TensorProduct DirectSum

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Cur[" Y "]" => effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.over Y).hom
local notation "Ord[" Y "]" =>
  OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ
local notation "betti[" Y "]" => DirectSum.congrLinearEquiv fun n =>
  (cochainModelComparison ℂ (TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over Y)))
    n).toLinearEquiv

open scoped Classical in
/-- A point of the cohomology with homogeneous coefficients has homogeneous coordinates without `z`
in the completed cone-bulk ring, and the quantum product at this point exists for the given
exponents of the curve classes. -/
theorem finiteSlice_point_data
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {Λ : Type} [AddCommGroup Λ] {D : AddSubmonoid Λ} (degΛ : Λ →+ ℤ)
    {degM : D →+ ℤ} (hdegM : ∀ b : D, degM b = degΛ b.1) {wt : D →+ ℝ} {d : Pos → ℕ} :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (data : ConeBulkCompletionData ℂ laur.carrier laur.grading D degM wt d)
      (_hpos : ∀ b : D, b ≠ 0 → 0 < wt b) (_hfin : ∀ B : ℝ, {b : D | wt b < B}.Finite)
      {A : Type} [Ring A] [Algebra ℂ A] (eA : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading] [SupercommutativeAlgebra A grading]
      (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (F : ℕ → Ideal A)
      (_hG : IsActualConeBulkStructure data eA grading 𝒜 F)
      {J : Type} [LinearOrder J] (enum : Pos ≃ J) (bulk : J → ℤ)
      (_hbulk : ∀ n, bulk (enum n) = 2 - (d n : ℤ))
      (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
      (_hunit : φ 0 = DirectSum.of _ 0
        (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
      (ex : Cur[Y] → Λ × ℤ) (hmem : ∀ β, (ex β).1 ∈ D)
      (_hdeg : ∀ β, degΛ (ex β).1 + (ex β).2 * du =
        actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) β)
      (pt : Λ × ℤ → (J →₀ ℕ) → Ord[Y])
      (_hsupp : ∀ l m, pt l m ≠ 0 → l.1 ∈ D ∧ (∀ a, Odd (d (enum.symm a)) → m a ≤ 1) ∧
        Even (degΛ l.1 + l.2 * du))
      (_hptdeg : ∀ l m n, (pt l m) n ≠ 0 →
        (n : ℤ) + (degΛ l.1 + l.2 * du) + m.sum (fun a e => (e : ℤ) * bulk a) = 2)
      (_hfinite : (∀ B : ℝ, {β | wt ⟨(ex β).1, hmem β⟩ < B}.Finite) ∨
        ((∀ (B : ℝ) (n : ℤ), {β | wt ⟨(ex β).1, hmem β⟩ < B ∧
            actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) β = n}.Finite) ∧
          ∀ k n, (pt (0, k) 0) n ≠ 0 → n = 0 ∨ n = 2)),
      ∃ (c : Multiplicative Cur[Y] → A) (u : Fin (L + 1) → A)
        (star : (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) →+
          (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) →+
          (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))),
        (∀ β n l m, productCoeffLinear laur data eA (fun b : D => b.val) enum.symm n l m (c β) =
          if n = 0 ∧ l = ex β.toAdd ∧ m = 0 then 1 else 0) ∧
        finiteSliceRegularProduct A grading 𝒜 F Y φ deg hφ c u star ∧
        (∀ i, u i ∈ grading (2 - (deg i : ℤ), ((deg i : ℤ) : ZMod 2))) ∧
        (∀ i n l m, productCoeffLinear laur data eA (fun b : D => b.val) enum.symm n l m (u i) =
          if n = 0 then ((quantumPoincareBasis Y φ).1.map betti[Y]).repr (pt l m) i else 0) ∧
        ∀ l m, ∑ i, productCoeffLinear laur data eA (fun b : D => b.val) enum.symm 0 l m (u i) •
          betti[Y] ((quantumPoincareBasis Y φ).1 i) = pt l m := by
  classical
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  intro data hpos hfin A _ _ eA grading _ _ 𝒜 _ F hG J _ enum bulk hbulk Y L φ deg hφ hunit ex hmem
    hdeg pt hsupp hptdeg hfinite
  let bY : Module.Basis (Fin (L + 1)) ℂ Ord[Y] := (quantumPoincareBasis Y φ).1.map betti[Y]
  have hbY : ∀ i n, n ≠ deg i → (bY i) n = 0 := by
    intro i n hn
    change (betti[Y] ((quantumPoincareBasis Y φ).1 i)) n = 0
    rw [DirectSum.coe_congrLinearEquiv, DirectSum.lmap_apply,
      quantumPoincareBasis_fst_degree_zero Y φ deg hφ i n hn, map_zero]
  have hrepr : ∀ y i, bY.repr y i ≠ 0 → y (deg i) ≠ 0 := fun y i h h0 =>
    h (finiteSlice_repr_eq_zero_of_component bY deg hbY y i h0)
  obtain ⟨u, hu, huC⟩ := finiteSlice_point_elements hdu.ne laur data hfin eA grading 𝒜 F hG
    (fun b : D => b.val) Subtype.val_injective enum bulk hbulk bY deg pt
    (fun l m h => ⟨⟨⟨l.1, (hsupp l m h).1⟩, rfl⟩, (hsupp l m h).2.1⟩)
    (fun β k m i h => by
      rw [hdegM]
      exact hptdeg (β.val, k) m (deg i) (hrepr _ i h))
    (fun β k m i h => by
      rw [hdegM]
      exact (hsupp (β.val, k) m fun h0 => h (by rw [h0, map_zero, Finsupp.zero_apply])).2.2)
  have hu0 : ∀ i k, bY.repr (pt (0, k) 0) i ≠ 0 → (deg i : ℤ) + k * du = 2 := by
    intro i k h
    have h1 := hptdeg (0, k) 0 (deg i) (hrepr _ i h)
    rw [Finsupp.sum_zero_index, map_zero, zero_add, add_zero] at h1
    exact h1
  obtain ⟨c, star, hc, hstar⟩ := finiteSlice_point_product hdu laur data hpos hfin eA grading 𝒜 F hG
    enum Y φ deg hφ hunit ex hmem
    (fun β => by
      rw [hdegM]
      exact hdeg β) u hu
    (fun i n l m hn => by rw [huC, ite_eq_right hn])
    (fun i hi k hk => by
      rw [huC, ite_eq_left rfl]
      by_contra h
      have h1 := hu0 i k h
      rw [hi] at h1
      have h2 : k * du = 0 := by linarith
      exact (mul_ne_zero hk hdu.ne) h2)
    (hfinite.imp (fun h => h) fun h => ⟨h.1, fun i hi hi2 k => by
      rw [huC, ite_eq_left rfl]
      by_contra h0
      rcases h.2 k (deg i) (hrepr _ i h0) with h1 | h1
      · exact quantumBasis_degree_ne_zero Y φ deg hφ hunit i hi h1
      · exact hi2 (by rw [h1]; rfl)⟩)
  refine ⟨c, u, star, hc, hstar, hu, huC, fun l m => ?_⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (bY.sum_repr (pt l m))
  rw [huC, ite_eq_left rfl]
  rfl

end HodgeAtoms
