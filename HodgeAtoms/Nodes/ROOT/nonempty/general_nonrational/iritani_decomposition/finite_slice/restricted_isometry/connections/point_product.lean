module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.curve_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.signed_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_pullback.degree_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.curve_bounds
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.correlator_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.nilpotent_part
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.structure_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.term_finiteness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word

/-!
The quantum product at a point without `z`, for curve classes sent to given exponents of the
completed cone-bulk ring.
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
local notation "Idx[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})
local notation "Cur[" Y "]" => effectiveNumericalCurveClasses (SmoothProjectiveComplexVariety.over Y).hom

/-- The coefficient of the empty bulk monomial vanishes with the signed coefficient at zero. -/
private theorem empty_coefficient_eq_zero
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      {J : Type} [LinearOrder J] (val : M → Λ) (_hval : Function.Injective val) (enum : Pos ≃ J)
      (z : ℕ) (β : M) (k : ℤ) (x : A),
      productCoeffLinear laur data e val enum.symm z (val β, k) 0 x = 0 →
      laur.presentation.coefficient z k (coneBulkCoefficient data β (0, ∅) (e x)) = 0 := by
  classical
  let _ : CommRing laur.1 := laur.2.1
  let _ : Algebra ℂ laur.1 := laur.2.2.1
  intro e J _ val hval enum z β k x h
  have hs := finiteSlice_signed_exponent laur data e val hval enum
    (fun j => 2 - (d (enum.symm j) : ℤ)) (fun n => by rw [enum.symm_apply_apply]) z β k (0, ∅) x
  simp only [Finsupp.sum_zero_index, Finset.sum_empty, add_zero] at hs
  rw [h] at hs
  refine (mul_eq_zero.mp hs.symm).resolve_left fun h0 => ?_
  have h1 := QRR.bulkKoszulSign_mul_self (fun j => 2 - (d (enum.symm j) : ℤ))
    (List.map (fun n : {a : Pos // Odd (d a)} => enum n.val) (Finset.sort ∅)).get
  rw [Int.cast_eq_zero.mp h0] at h1
  exact zero_ne_one ((mul_zero (0 : ℤ)).symm.trans h1)

open scoped Classical in
/-- The quantum product at a point whose coordinates have no `z`: the curve monomials have the given
exponents, and the sums defining the product are finite either because only finitely many curve
classes lie below each energy, or because this holds in each degree and the coordinates of degrees
other than `0` and `2` have no constant term. -/
theorem finiteSlice_point_product
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {Λ : Type} [AddCommGroup Λ] {Q : AddSubmonoid Λ}
    {degM : Q →+ ℤ} {wt : Q →+ ℝ} {d : Pos → ℕ} :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (data : ConeBulkCompletionData ℂ laur.carrier laur.grading Q degM wt d)
      (_hpos : ∀ b : Q, b ≠ 0 → 0 < wt b) (_hfin : ∀ B : ℝ, {b : Q | wt b < B}.Finite)
      {A : Type} [Ring A] [Algebra ℂ A] (eA : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading] [SupercommutativeAlgebra A grading]
      (𝒜 : ZMod 2 → Submodule ℂ A) [GradedAlgebra 𝒜] (F : ℕ → Ideal A)
      (_hG : IsActualConeBulkStructure data eA grading 𝒜 F)
      {J : Type} [LinearOrder J] (enum : Pos ≃ J)
      (Y : SmoothProjectiveComplexVariety) {L : ℕ}
      (φ : Module.Basis (Fin (L + 1)) ℚ
        (⨁ n : ℕ, Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) n))
      (deg : Fin (L + 1) → ℕ) (hφ : ∀ j, ∃ a, φ j = DirectSum.of _ (deg j) a)
      (_hunit : φ 0 = DirectSum.of _ 0
        (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Y.over))))
      (ex : Cur[Y] → Λ × ℤ) (hmem : ∀ β, (ex β).1 ∈ Q)
      (_hdeg : ∀ β, degM ⟨(ex β).1, hmem β⟩ + (ex β).2 * du =
        actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) β)
      (u : Fin (L + 1) → A)
      (_hu : ∀ i, u i ∈ grading (2 - (deg i : ℤ), ((deg i : ℤ) : ZMod 2)))
      (_hz : ∀ i n l m, n ≠ 0 →
        productCoeffLinear laur data eA (fun b : Q => b.val) enum.symm n l m (u i) = 0)
      (_h2 : ∀ i, (deg i : ℤ) = 2 → ∀ k, k ≠ 0 →
        productCoeffLinear laur data eA (fun b : Q => b.val) enum.symm 0 (0, k) 0 (u i) = 0)
      (_hfinite : (∀ B : ℝ, {β | wt ⟨(ex β).1, hmem β⟩ < B}.Finite) ∨
        ((∀ (B : ℝ) (n : ℤ), {β | wt ⟨(ex β).1, hmem β⟩ < B ∧
            actualNovikovGrading Y.over (TopologicalSpace.dim Y.over.left) β = n}.Finite) ∧
          ∀ i, i ≠ 0 → (deg i : ℤ) ≠ 2 → ∀ k,
            productCoeffLinear laur data eA (fun b : Q => b.val) enum.symm 0 (0, k) 0 (u i) = 0)),
      ∃ (c : Multiplicative Cur[Y] → A)
        (star : (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) →+
          (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n)) →+
          (A ⊗[ℂ] (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n))),
        (∀ β n l m, productCoeffLinear laur data eA (fun b : Q => b.val) enum.symm n l m (c β) =
          if n = 0 ∧ l = ex β.toAdd ∧ m = 0 then 1 else 0) ∧
        finiteSliceRegularProduct A grading 𝒜 F Y φ deg hφ c u star := by
  classical
  let _ : CommRing laur.carrier := laur.commRing
  let _ : Algebra ℂ laur.carrier := laur.algebra
  intro data hpos hfin A _ _ eA grading _ _ 𝒜 _ F hG J _ enum Y L φ deg hφ hunit ex hmem hdeg u hu
    hz h2 hfinite
  have hval : Function.Injective (fun b : Q => b.val) := Subtype.val_injective
  let c : Multiplicative Cur[Y] → A := fun β =>
    eA.symm (degreewiseCompletionCanonicalMap data.quotData
      ((laur.presentation.polynomialMap (LaurentPolynomial.T (ex β.toAdd).2) ⊗ₜ[ℂ]
        AddMonoidAlgebra.single (⟨(ex β.toAdd).1, hmem β.toAdd⟩ : Q) (1 : ℂ)) ⊗ₜ[ℂ] 1))
  have hb : ∀ β : Cur[Y], c (Multiplicative.ofAdd β) ∈
      grading ((ex β).2 * du + degM ⟨(ex β).1, hmem β⟩, 0) ∧
      ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ≤ wt ⟨(ex β).1, hmem β⟩ → c (Multiplicative.ofAdd β) ∈ F m :=
    fun β => fourierCurveTensor_bounds laur data eA grading 𝒜 F hG
      ⟨(ex β).1, hmem β⟩ (ex β).2 (c (Multiplicative.ofAdd β)) rfl
  have hcurve : ∀ β : Multiplicative Cur[Y], c β ∈ grading (actualNovikovGrading Y.over
      (TopologicalSpace.dim Y.over.left) (Multiplicative.toAdd β), 0) := by
    intro β
    rw [← hdeg β.toAdd, add_comm]
    exact (hb β.toAdd).1
  have hlow : ∀ (β : Cur[Y]) (m : ℕ), c (Multiplicative.ofAdd β) ∉ F m →
      wt ⟨(ex β).1, hmem β⟩ < ((m + 1 : ℕ) : ℝ) := fun β m h =>
    lt_of_not_ge fun hle => h ((hb β).2 m hle)
  have hval0 : (0 : Λ) = (fun b : Q => b.val) 0 := rfl
  have hzero : ∀ i, (∀ k, productCoeffLinear laur data eA (fun b : Q => b.val) enum.symm 0
      (0, k) 0 (u i) = 0) → coneBulkCoefficient data 0 (0, ∅) (eA (u i)) = 0 := by
    intro i hi
    apply laur.presentation.eq_zero_of_coefficient
    intro j k
    apply empty_coefficient_eq_zero laur data eA (fun b : Q => b.val) hval enum j 0 k (u i)
    by_cases hj : j = 0
    · subst hj
      exact hi k
    · exact hz i j _ _ hj
  have hnil : ∀ x : A, coneBulkCoefficient data 0 (0, ∅) (eA x) = 0 →
      ∀ m : ℕ, ∃ N, ∀ n ≥ N, x ^ n ∈ F m :=
    fun x hx m => IsActualConeBulkStructure.pow_tendsto laur data eA grading 𝒜 F hG hpos hfin x hx m
  have hdiv : ∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) = 2}, ∃ (h : ℂ) (v : A),
      u l.1 = algebraMap ℂ A h + v ∧ ∀ m, ∃ n₀, ∀ n ≥ n₀, v ^ n ∈ F m := by
    intro l
    let c0 : ℂ := laur.presentation.coefficient 0 0 (coneBulkCoefficient data 0 (0, ∅) (eA (u l.1)))
    refine ⟨c0, u l.1 - algebraMap ℂ A c0, by simp, hnil _ ?_⟩
    apply laur.presentation.eq_zero_of_coefficient
    intro j k
    rw [map_sub, AlgEquiv.commutes, map_sub, map_sub, Algebra.algebraMap_eq_smul_one, map_smul,
      map_smul, coneBulkCoefficient_one_eq_ite, ite_eq_left ⟨rfl, rfl⟩, laurentCoefficient_one]
    by_cases hj : j = 0
    · subst hj
      by_cases hk : k = 0
      · subst hk
        simp [c0]
      · rw [empty_coefficient_eq_zero laur data eA (fun b : Q => b.val) hval enum 0 0 k (u l.1)
          (h2 l.1 l.2.2 k hk)]
        simp [hk]
    · rw [empty_coefficient_eq_zero laur data eA (fun b : Q => b.val) hval enum j 0 k (u l.1)
        (hz l.1 j _ _ hj)]
      simp [hj]
  have hsc := fun (i j : ZMod 2) (x y : A) (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) =>
    IsActualConeBulkStructure.supercommute (data := data) (e := eA) (grading := grading) (𝒜 := 𝒜)
      (F := F) hG i j x y hx hy
  have hle : ∀ (w : ℤ) (p : ZMod 2) (x : A), x ∈ grading (w, p) → x ∈ 𝒜 p := fun w p x hx =>
    IsActualConeBulkStructure.grading_le (data := data) (e := eA) (grading := grading) (𝒜 := 𝒜)
      (F := F) hG w p x hx
  have hterm : ∀ (i j k : Fin (L + 1)) m,
      {p : Multiplicative Cur[Y] × ({l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} → ℕ) |
        reducedCorrelatorCoefficient Y φ deg hφ i j k (Multiplicative.toAdd p.1) p.2 ≠ 0 ∧
          c p.1 * (((Finset.univ : Finset {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}).sort
            (· ≤ ·)).map (fun l => (u l.1) ^ (p.2 l))).prod ∉ F m}.Finite := by
    intro i j k m
    rcases hfinite with hf | ⟨hf, hc⟩
    · exact termFinite_of_coeffFinite (𝒜 := 𝒜)
        (u := fun l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2} => u l.1) hsc c
        (fun β => hle _ 0 _ (hcurve β))
        (fun β P => reducedCorrelatorCoefficient Y φ deg hφ i j k (Multiplicative.toAdd β) P)
        (fun β => reducedCorrelatorCoefficient_finite Y φ deg hφ hunit i j k (Multiplicative.toAdd β))
        (F m) ((hf ((m + 1 : ℕ) : ℝ)).subset fun β hβ => hlow β m hβ)
    · let u' : Fin (L + 1) → A := fun l => if l ≠ 0 ∧ (deg l : ℤ) ≠ 2 then u l else 0
      have hu' : ∀ l : {l : Fin (L + 1) // l ≠ 0 ∧ (deg l : ℤ) ≠ 2}, u' l.1 = u l.1 :=
        fun l => ite_eq_left l.2
      have h := termFinite_of_curveDegreeFinite 𝒜 hsc Y φ deg hφ i j k (F m) u'
        (fun l => by
          by_cases hl : l ≠ 0 ∧ (deg l : ℤ) ≠ 2
          · rw [show u' l = u l from ite_eq_left hl]
            exact hle _ _ _ (hu l)
          · rw [show u' l = 0 from ite_eq_right hl]
            exact zero_mem _)
        (fun l => by
          by_cases hl : l ≠ 0 ∧ (deg l : ℤ) ≠ 2
          · rw [show u' l = u l from ite_eq_left hl]
            exact hnil _ (hzero l (hc l hl.1 hl.2)) m
          · rw [show u' l = 0 from ite_eq_right hl]
            exact ⟨1, fun n hn => by
              rw [zero_pow (by omega)]
              exact zero_mem _⟩)
        (fun β => c (Multiplicative.ofAdd β)) (fun β => hle _ 0 _ (hcurve (Multiplicative.ofAdd β)))
        (fun n => (hf ((m + 1 : ℕ) : ℝ) n).subset fun β hβ => ⟨hlow β m hβ.1, hβ.2⟩)
      simp only [hu'] at h
      exact h
  have : FiniteDimensional ℂ
      (⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint Y.over)) n) :=
    Module.Finite.of_basis (quantumPoincareBasis Y φ).1
  obtain ⟨star, hstar⟩ := finiteSlice_regular_product_exists data eA grading 𝒜 F hG Y φ deg hφ
    hunit c hcurve u hu hdiv hterm
  refine ⟨c, star, fun β n l m => ?_, hstar⟩
  exact productCoeffLinear_laurentCurve hdu laur data eA (fun b : Q => b.val) hval enum.symm
    ⟨(ex β.toAdd).1, hmem β.toAdd⟩ (ex β.toAdd).2 n l m

end HodgeAtoms
