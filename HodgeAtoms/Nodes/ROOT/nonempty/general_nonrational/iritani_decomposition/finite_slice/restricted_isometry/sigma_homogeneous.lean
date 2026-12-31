module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_degree_parity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.sigma_transport

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.finite_approximation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_completion_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.connection_intertwiner_derivatives.diagonal_scalar
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.monomial_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.cone_bulk_coeff_vanishes_on_limπ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.level_lift_eq_zero_of_forall_limπ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.degreewise_component_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.mem_grading_of_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.parity_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Algebra.MonoidAlgebra.Module
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.Data.Multiset.Sort

public section

open CategoryTheory
open scoped TensorProduct Classical DirectSum
open HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIdx[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "Scal[" data "," s "]" =>
  degreewiseCompletionCanonicalMap (data).quotData ((s ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)
local notation "Curve[" data "," β "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] 1)
local notation "Bulk[" data "," d "," a "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d a)
local notation "Word[" b "," ν "]" =>
  (List.map (fun a => b (Subtype.val a) ^ (Prod.fst ν) a) (Finset.sort (Prod.fst ν).support)).prod *
    (List.map (fun a => b (Subtype.val a)) (Finset.sort (Prod.snd ν))).prod

/-- A continuous algebra map of completed cone-and-bulk algebras that fixes the Laurent scalars and
the curve monomials and sends every bulk coordinate to an element of the same degree and parity
sends homogeneous elements to homogeneous elements. -/
theorem coneBulkMap_homogeneous
    {du : ℤ} (hdu : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {f : M →+ ℤ} {w v : M →+ ℝ}
    {d t : {a : ℕ // 0 < a} → ℕ}
    (D : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ f w d)
    (E : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 M _ f v t) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let coeffD (x : coneBulkCompletedAlgebra D) (c : M)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
        (p : ℕ) (n : ℤ) : ℂ :=
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n (coneBulkCoefficient D c mb x)
    let coeffE (x : coneBulkCompletedAlgebra E) (c : M)
        (mb : ({a : {n : ℕ // 0 < n} // Even (t a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (t a)})
        (p : ℕ) (n : ℤ) : ℂ :=
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n (coneBulkCoefficient E c mb x)
    ∀ (σ : coneBulkCompletedAlgebra D →ₐ[ℂ] coneBulkCompletedAlgebra E),
      (∀ x, σ (laurentConeBulkScalar du laur M f w d D x) =
        laurentConeBulkScalar du laur M f v t E x) →
      (∀ k, σ ((laurentConeBulkGenerators du laur M f w d D).2.2.1 k) =
        (laurentConeBulkGenerators du laur M f v t E).2.2.1 k) →
      (∀ n, ∃ m, ∀ x, ConeBulkTruncationZero D m x → ConeBulkTruncationZero E n (σ x)) →
      (∀ a c mb p n, coeffE (σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a)) c mb p n ≠ 0 →
        2 * (p : ℤ) + n * du + f c + (CountableSuperPolynomialAlgebra.monomialBidegree t mb).1 =
            2 - (d a : ℤ) ∧ (mb.2.card : ZMod 2) = (d a : ZMod 2)) →
      ∀ (W : ℤ) (q : ZMod 2) (x : coneBulkCompletedAlgebra D),
        (∀ c mb p n, coeffD x c mb p n ≠ 0 →
          2 * (p : ℤ) + n * du + f c + (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1 =
            W ∧ (mb.2.card : ZMod 2) = q) →
        ∀ c mb p n, coeffE (σ x) c mb p n ≠ 0 →
          2 * (p : ℤ) + n * du + f c + (CountableSuperPolynomialAlgebra.monomialBidegree t mb).1 =
            W ∧ (mb.2.card : ZMod 2) = q := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  letI : Ring (NatBulkSuperPolynomialAlgebra ℂ d) := Algebra.TensorProduct.instRing
  letI : Ring (NatBulkSuperPolynomialAlgebra ℂ t) := Algebra.TensorProduct.instRing
  letI : Ring (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ M) := Algebra.TensorProduct.instRing
  letI : Ring ((laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
    NatBulkSuperPolynomialAlgebra ℂ d) := Algebra.TensorProduct.instRing
  dsimp only
  intro σ hs hq hcont hbulk
  intro W q x hx c mb p n hne
  let eE : coneBulkCompletedAlgebra E ≃ₐ[ℂ] coneBulkCompletedAlgebra E :=
    AlgEquiv.refl (R := ℂ) (A₁ := coneBulkCompletedAlgebra E)
  obtain ⟨stE, hEtwo, hEactual, hEbMem⟩ := actualConeBulkSuperGrading_exists E eE
  letI : GradedRing stE.1 := stE.2.1
  obtain ⟨m, hm⟩ := hcont (coneBulkCoefficientLevel v c mb)
  have hphi_zero : ∀ y : coneBulkCompletedAlgebra D,
      ConeBulkTruncationZero D m y →
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
        (coneBulkCoefficient E c mb (σ y)) = 0 := by
    intro y hy
    have htr := hm y hy
    have hcb : coneBulkCoefficient E c mb (σ y) = 0 := by
      rw [coneBulkCoefficient_eq_levelLift E c mb (σ y)]
      exact degreewiseCompletionLevelLift_eq_zero_of_forall_limπ E.quotData
        (coneTensorCoefficient (R := ℂ) (S := laur.1) (M := M) t c mb)
        (coneTensorCoefficient_eq_zero_of_mem E c mb) (σ y) fun w =>
          coneBulkTruncationZero_component E (coneBulkCoefficientLevel v c mb)
            (σ y) htr w
    rw [hcb]
    exact map_zero _
  let Bbulk : Module.Basis (BulkIdx[d]) ℂ (NatBulkSuperPolynomialAlgebra ℂ d) :=
    (MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
      ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)
  have hterm_eq : ∀ (z : laur.1) (β : M) (ν : BulkIdx[d]),
      Scal[D, z] * Curve[D, β] * Word[(fun a => Bulk[D, d, a]), ν] =
        degreewiseCompletionCanonicalMap D.quotData
          ((z ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] Bbulk ν) := by
    intro z β ν
    let incBulk : NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ]
        ((laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
          NatBulkSuperPolynomialAlgebra ℂ d) :=
      Algebra.TensorProduct.includeRight (R := ℂ)
        (A := laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ M)
        (B := NatBulkSuperPolynomialAlgebra ℂ d)
    let bulkMap : NatBulkSuperPolynomialAlgebra ℂ d →ₐ[ℂ]
        coneBulkCompletedAlgebra D :=
      (degreewiseCompletionCanonicalMap D.quotData).comp incBulk
    have hBulk_eq : ∀ a : {n : ℕ // 0 < n},
        Bulk[D, d, a] = bulkMap (natBulkGenerator ℂ d a) := by
      intro a
      simp [bulkMap, incBulk, Algebra.TensorProduct.one_def]
    have hWordBulk : ∀ ν : BulkIdx[d],
        ((List.map (fun a : EvenIdx[d] => (natBulkGenerator ℂ d a.1) ^ (ν.1 a))
          (Finset.sort ν.1.support)).prod) *
        ((List.map (fun a : OddIdx[d] => natBulkGenerator ℂ d a.1)
          (Finset.sort ν.2)).prod) = Bbulk ν := by
      intro ν
      have hEvenList : ∀ L : List (EvenIdx[d]),
          (L.map (fun a : EvenIdx[d] => (natBulkGenerator ℂ d a.1) ^ (ν.1 a))).prod =
            ((L.map (fun a : EvenIdx[d] =>
              (MvPolynomial.X a : MvPolynomial EvenIdx[d] ℂ) ^ (ν.1 a))).prod) ⊗ₜ[ℂ] 1 := by
        intro L
        induction L with
        | nil => simp [Algebra.TensorProduct.one_def]
        | cons a L ih =>
            simp only [List.map_cons, List.prod_cons]
            rw [ih, natBulkGenerator_of_even ℂ d a.1 a.2,
              Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul]
            simp
      have hOddList : ∀ L : List (OddIdx[d]),
          (L.map (fun a : OddIdx[d] => natBulkGenerator ℂ d a.1)).prod =
            (1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ]
              (L.map (fun a : OddIdx[d] =>
                ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ)))).prod := by
        intro L
        induction L with
        | nil => simp [Algebra.TensorProduct.one_def]
        | cons a L ih =>
            simp only [List.map_cons, List.prod_cons]
            rw [ih, natBulkGenerator_of_odd ℂ d a.1 a.2,
              Algebra.TensorProduct.tmul_mul_tmul]
            simp
      have hMono : ((Finset.sort ν.1.support).map
            (fun a : EvenIdx[d] =>
              (MvPolynomial.X a : MvPolynomial EvenIdx[d] ℂ) ^ (ν.1 a))).prod =
          MvPolynomial.monomial ν.1 (1 : ℂ) := by
        rw [MvPolynomial.monomial_eq, MvPolynomial.C_1, one_mul]
        rw [Finsupp.prod, Finset.prod_eq_multiset_prod]
        rw [← Multiset.prod_map_sort
          (r := fun a b : EvenIdx[d] => a ≤ b)
          (fun a => (MvPolynomial.X a : MvPolynomial EvenIdx[d] ℂ) ^ (ν.1 a))
          ν.1.support.val]
        rfl
      have hOddBasis : ((Finset.sort ν.2).map
            (fun a : OddIdx[d] => ExteriorAlgebra.ι ℂ (Finsupp.single a (1 : ℂ)))).prod =
          (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra ν.2 := by
        rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]
        simp [List.map_map, Finsupp.coe_basisSingleOne, Function.comp_def]
      have hBbulk_eq : Bbulk ν =
          (MvPolynomial.monomial ν.1 (1 : ℂ)) ⊗ₜ[ℂ]
            ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra ν.2) := by
        change ((MvPolynomial.basisMonomials (EvenIdx[d]) ℂ).tensorProduct
          ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)) ν = _
        rw [Module.Basis.tensorProduct_apply, MvPolynomial.coe_basisMonomials]
      rw [hEvenList, hOddList, hMono, hOddBasis, hBbulk_eq,
        Algebra.TensorProduct.tmul_mul_tmul]
      simp
    have hWordCanon : ∀ ν : BulkIdx[d],
        Word[(fun a => Bulk[D, d, a]), ν] =
          degreewiseCompletionCanonicalMap D.quotData
            (((1 : laur.1) ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] Bbulk ν) := by
      intro ν
      have hEvenMap : ∀ L : List (EvenIdx[d]),
          (L.map (fun a : EvenIdx[d] => (Bulk[D, d, a.1]) ^ (ν.1 a))).prod =
            bulkMap ((L.map (fun a : EvenIdx[d] =>
              (natBulkGenerator ℂ d a.1) ^ (ν.1 a))).prod) := by
        intro L
        let Mlist := L.map (fun a : EvenIdx[d] =>
          (natBulkGenerator ℂ d a.1) ^ (ν.1 a))
        have hmap : L.map (fun a : EvenIdx[d] => (Bulk[D, d, a.1]) ^ (ν.1 a)) =
            Mlist.map (fun x => bulkMap x) := by
          dsimp [Mlist]
          rw [List.map_map]
          apply List.map_congr_left
          intro a ha
          rw [hBulk_eq a.1]
          exact (map_pow bulkMap (natBulkGenerator ℂ d a.1) (ν.1 a)).symm
        rw [hmap]
        exact (map_list_prod bulkMap Mlist).symm
      have hOddMap : ∀ L : List (OddIdx[d]),
          (L.map (fun a : OddIdx[d] => Bulk[D, d, a.1])).prod =
            bulkMap ((L.map (fun a : OddIdx[d] =>
              natBulkGenerator ℂ d a.1)).prod) := by
        intro L
        have hmap : L.map (fun a : OddIdx[d] => Bulk[D, d, a.1]) =
            (L.map (fun a : OddIdx[d] => natBulkGenerator ℂ d a.1)).map
              (fun x => bulkMap x) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro a ha
          exact hBulk_eq a.1
        rw [hmap]
        exact (map_list_prod bulkMap
          (L.map (fun a : OddIdx[d] => natBulkGenerator ℂ d a.1))).symm
      change ((List.map (fun a : EvenIdx[d] => (Bulk[D, d, a.1]) ^ (ν.1 a))
          (Finset.sort ν.1.support)).prod) *
        ((List.map (fun a : OddIdx[d] => Bulk[D, d, a.1])
          (Finset.sort ν.2)).prod) = _
      rw [hEvenMap, hOddMap, ← map_mul, ← hWordBulk ν]
      simp [bulkMap, incBulk, Algebra.TensorProduct.one_def]
    rw [hWordCanon ν, ← map_mul, ← map_mul]
    congr 1
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  obtain ⟨s, hsapprox, hscoeff⟩ :=
    coneBulk_exists_finite_approximation D x m (m + 2)
  let P : M × BulkIdx[d] → Prop := fun t =>
    coneBulkCoefficientLevel w t.1 t.2 ≤ m + 2
  let termD : M × BulkIdx[d] → laur.1 → coneBulkCompletedAlgebra D := fun t z =>
    Scal[D, z] * Curve[D, t.1] * Word[(fun a => Bulk[D, d, a]), t.2]
  have hsapprox' : ConeBulkTruncationZero D m (x - s.sum fun t z => termD t z) := by
    simpa only [termD] using hsapprox
  let y_low : coneBulkCompletedAlgebra D :=
    ∑ t ∈ s.support, if P t then termD t (s t) else 0
  let y_high : coneBulkCompletedAlgebra D :=
    ∑ t ∈ s.support, if P t then 0 else termD t (s t)
  have hsum_split : s.sum (fun t z => termD t z) = y_low + y_high := by
    rw [Finsupp.sum]
    dsimp [y_low, y_high]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => ?_
    by_cases hP : P t <;> simp [hP]
  have htrunc_term : ∀ (t : M × BulkIdx[d]), ¬ P t → ∀ z : laur.1,
      ConeBulkTruncationZero D m (termD t z) := by
    intro t hPt z
    obtain ⟨β, ν⟩ := t
    have hlev : m + 2 < coneBulkCoefficientLevel w β ν := by
      have h := hPt
      dsimp [P] at h
      omega
    have hdisj : ((m + 1 : ℕ) : ℝ) ≤ w β ∨
        ¬ ((∀ a : EvenIdx[d], (a.1.1 ≤ m + 1 → ν.1 a < m + 1) ∧
              (m + 1 < a.1.1 → ν.1 a = 0)) ∧
           (∀ a ∈ ν.2, a.1.1 ≤ m + 1 ∧ 0 < m)) := by
      by_cases hwt : w β < ((m + 1 : ℕ) : ℝ)
      · right
        intro hsurv
        have hle := coneBulkCoefficientLevel_le_of_surviving β ν m hwt hsurv
        omega
      · left
        exact le_of_not_gt hwt
    have hraw := coneBulk_term_mem_ideal D m z β ν hdisj
    have hrawJ : ((z ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ]
        ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
          ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)) ν) ∈
        D.J m := by
      simpa using hraw
    have hterm_raw : termD (β, ν) z =
        degreewiseCompletionCanonicalMap D.quotData
          ((z ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] Bbulk ν) := by
      simpa [termD, Bbulk] using hterm_eq z β ν
    rw [hterm_raw]
    refine coneBulkTruncationZero_of_components D m _ fun w' => ?_
    exact limπ_canonicalMap_eq_zero_of_mem_J D.quotData m hrawJ w'
  have htrunc_zero : ConeBulkTruncationZero D m (0 : coneBulkCompletedAlgebra D) := by
    refine coneBulkTruncationZero_of_components D m 0 fun w => ?_
    have hcomp0 : degreewiseCompletionComponent D.quotData
        (0 : coneBulkCompletedAlgebra D) w = 0 := by
      rw [degreewiseCompletionComponent_eq_apply]
      change (show ⨁ i : ℤ, ↥((D.quotData.quotientTower i).lim) from
        (0 : coneBulkCompletedAlgebra D)) w = 0
      exact DirectSum.zero_apply w
    rw [hcomp0, map_zero]
  have htrunc_add : ∀ {u v : coneBulkCompletedAlgebra D},
      ConeBulkTruncationZero D m u → ConeBulkTruncationZero D m v →
      ConeBulkTruncationZero D m (u + v) := by
    intro u v hu hv
    refine coneBulkTruncationZero_of_components D m (u + v) fun w => ?_
    rw [degreewiseCompletionComponent_add D.quotData, map_add,
      coneBulkTruncationZero_component D m u hu w,
      coneBulkTruncationZero_component D m v hv w, add_zero]
  have hsum_trunc : ∀ (T : Finset (M × BulkIdx[d]))
      (g : M × BulkIdx[d] → coneBulkCompletedAlgebra D),
      (∀ t ∈ T, ConeBulkTruncationZero D m (g t)) →
      ConeBulkTruncationZero D m (∑ t ∈ T, g t) := by
    intro T g hg
    induction T using Finset.induction_on with
    | empty => simpa using htrunc_zero
    | insert a T' ha ih =>
      rw [Finset.sum_insert ha]
      exact htrunc_add (hg a (Finset.mem_insert_self a T'))
        (ih fun t ht => hg t (Finset.mem_insert_of_mem ht))
  have hy_high_trunc : ConeBulkTruncationZero D m y_high := by
    dsimp [y_high]
    refine hsum_trunc s.support (fun t => if P t then 0 else termD t (s t)) fun t ht => ?_
    by_cases hP : P t
    · simp only [if_pos hP]
      exact htrunc_zero
    · simp only [if_neg hP]
      exact htrunc_term t hP (s t)
  have hxy : ConeBulkTruncationZero D m (x - y_low) := by
    have hsum_sub : s.sum (fun t z => termD t z) - y_low = y_high := by
      rw [hsum_split]
      abel
    have heq : x - y_low =
        (x - s.sum (fun t z => termD t z)) +
          (s.sum (fun t z => termD t z) - y_low) := by
      abel
    rw [heq, hsum_sub]
    exact htrunc_add hsapprox' hy_high_trunc
  have hcoeff_eq :
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
        (coneBulkCoefficient E c mb (σ x)) =
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
        (coneBulkCoefficient E c mb (σ y_low)) := by
    have hsub := hphi_zero (x - y_low) hxy
    rw [map_sub σ x y_low, map_sub (coneBulkCoefficient E c mb),
      map_sub (LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n)] at hsub
    exact sub_eq_zero.mp hsub
  have hσ_term_mem : ∀ t ∈ s.support, P t →
      σ (termD t (s t)) ∈ stE.1 (W, q) := by
    intro t ht hPt
    obtain ⟨β, ν⟩ := t
    have hlev_le : coneBulkCoefficientLevel w β ν ≤ m + 2 := by
      simpa [P] using hPt
    have hs_eq : s (β, ν) = coneBulkCoefficient D β ν x :=
      hscoeff β ν hlev_le
    have hs_ne : s (β, ν) ≠ 0 := Finsupp.mem_support_iff.mp ht
    have hc_ne : coneBulkCoefficient D β ν x ≠ 0 := by
      rw [← hs_eq]
      exact hs_ne
    have hex : ∃ (jj : ℕ) (k : ℤ),
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 jj k
          (coneBulkCoefficient D β ν x) ≠ 0 := by
      by_contra h
      push_neg at h
      exact hc_ne (LaurentCompletionPresentation.eq_zero_of_coefficient
        laur.2.2.2.2 (coneBulkCoefficient D β ν x) h)
    obtain ⟨jj0, k0, hcoef0⟩ := hex
    have hsrc := hx β ν jj0 k0 (by simpa using hcoef0)
    have hν_par : (CountableSuperPolynomialAlgebra.monomialBidegree d ν).2 = q := by
      have hbideg : (CountableSuperPolynomialAlgebra.monomialBidegree d ν).2 =
          (ν.2.card : ZMod 2) := by
        simpa using congrArg Prod.snd
          (CountableSuperPolynomialAlgebra.monomialBidegree_def d ν)
      exact hbideg.trans hsrc.2
    let kdeg : ℤ := W - f β - (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1
    have hs_mem : s (β, ν) ∈ laur.2.2.2.1 kdeg := by
      have hhom : ∀ j k, LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k
          (s (β, ν)) ≠ 0 → (j : ℤ) * 2 + k * du = kdeg := by
        intro j k hjne
        have hjne' : LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k
            (coneBulkCoefficient D β ν x) ≠ 0 := by
          rw [← hs_eq]
          exact hjne
        have hsrcj := hx β ν j k (by simpa using hjne')
        dsimp [kdeg]
        linarith [hsrcj.1]
      exact laurent_mem_grading_of_coefficient laur.2.2.2.2 kdeg (s (β, ν)) hhom
    have hσ_scal : σ (Scal[D, s (β, ν)]) = Scal[E, s (β, ν)] := by
      have h1 := hs (s (β, ν))
      rw [laurentConeBulkScalar_apply du laur M f w d D (s (β, ν))] at h1
      rw [laurentConeBulkScalar_apply du laur M f v t E (s (β, ν))] at h1
      exact h1
    have hσ_curve : σ (Curve[D, β]) = Curve[E, β] := by
      have h1 := hq β
      rw [laurentConeBulkGenerators_curve du laur M f w d D β] at h1
      rw [laurentConeBulkGenerators_curve du laur M f v t E β] at h1
      exact h1
    have hσ_word : ∀ ν : BulkIdx[d],
        σ (Word[(fun a => Bulk[D, d, a]), ν]) =
          Word[(fun a => σ (Bulk[D, d, a])), ν] := by
      intro ν
      have hEvenMap : ∀ L : List (EvenIdx[d]),
          σ ((L.map (fun a : EvenIdx[d] => (Bulk[D, d, a.1]) ^ (ν.1 a))).prod) =
            (L.map (fun a : EvenIdx[d] =>
              (σ (Bulk[D, d, a.1])) ^ (ν.1 a))).prod := by
        intro L
        rw [map_list_prod σ]
        rw [List.map_map]
        congr 1
        apply List.map_congr_left
        intro a ha
        exact map_pow σ (Bulk[D, d, a.1]) (ν.1 a)
      have hOddMap : ∀ L : List (OddIdx[d]),
          σ ((L.map (fun a : OddIdx[d] => Bulk[D, d, a.1])).prod) =
            (L.map (fun a : OddIdx[d] => σ (Bulk[D, d, a.1]))).prod := by
        intro L
        rw [map_list_prod σ]
        rw [List.map_map]
        rfl
      change σ (((List.map (fun a : EvenIdx[d] => (Bulk[D, d, a.1]) ^ (ν.1 a))
          (Finset.sort ν.1.support)).prod) *
        ((List.map (fun a : OddIdx[d] => Bulk[D, d, a.1])
          (Finset.sort ν.2)).prod)) =
        ((List.map (fun a : EvenIdx[d] =>
          (σ (Bulk[D, d, a.1])) ^ (ν.1 a))
          (Finset.sort ν.1.support)).prod) *
        ((List.map (fun a : OddIdx[d] => σ (Bulk[D, d, a.1]))
          (Finset.sort ν.2)).prod)
      rw [map_mul, hEvenMap, hOddMap]
    have hsc_eq : Scal[E, s (β, ν)] * Curve[E, β] =
        degreewiseCompletionCanonicalMap E.quotData
          ((s (β, ν) ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] 1) := by
      rw [← map_mul]
      congr 1
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    have hbase_mem : Scal[E, s (β, ν)] * Curve[E, β] ∈
        stE.1 (kdeg + f β, 0) := by
      have hcanon := canonicalMonomial_mem_grading E eE stE.1 stE.2.2.2.1
        stE.2.2.2.2.2 hEactual (s (β, ν)) kdeg hs_mem β
      rw [hsc_eq]
      simpa [eE] using hcanon
    let imgBulk : {a : ℕ // 0 < a} → coneBulkCompletedAlgebra E :=
      fun a => σ (Bulk[D, d, a])
    have himg_mem : ∀ a : {a : ℕ // 0 < a},
        imgBulk a ∈ stE.1 (2 - (d a : ℤ), (d a : ZMod 2)) := by
      intro a
      refine mem_grading_of_laurentCoefficients (laur := laur) (data := E)
        (e := eE) (grading := stE.1) (parity := stE.2.2.2.1)
        (F := stE.2.2.2.2.2) (hG := hEactual)
        (w := 2 - (d a : ℤ)) (p := (d a : ZMod 2)) (imgBulk a) ?_
      intro b nu j k hjne
      have h_e : eE (imgBulk a) =
          σ ((laurentConeBulkGenerators du laur M f w d D).2.2.2 a) := by
        dsimp [eE, imgBulk]
        rw [← laurentConeBulkGenerators_bulk du laur M f w d D a]
      rw [h_e] at hjne
      have hb := hbulk a b nu j k hjne
      refine ⟨?_, ?_⟩
      · rw [mul_comm (j : ℤ) 2]
        exact hb.1
      have hbid_t : (CountableSuperPolynomialAlgebra.monomialBidegree t nu).2 =
          (nu.2.card : ZMod 2) := by
        simpa using congrArg Prod.snd
          (CountableSuperPolynomialAlgebra.monomialBidegree_def t nu)
      exact hbid_t.trans hb.2
    have hparZero : ∀ a : EvenIdx[d], ((d a.1 : ℕ) : ZMod 2) = 0 := by
      intro a
      exact (ZMod.natCast_eq_zero_iff_even).mpr a.2
    have hparOne : ∀ a : OddIdx[d], ((d a.1 : ℕ) : ZMod 2) = 1 := by
      intro a
      exact (ZMod.natCast_eq_one_iff_odd).mpr a.2
    have hword_mem : ∀ ν : BulkIdx[d],
        Word[(fun a => imgBulk a), ν] ∈
          stE.1 ((CountableSuperPolynomialAlgebra.monomialBidegree d ν).1,
            (CountableSuperPolynomialAlgebra.monomialBidegree d ν).2) := by
      intro ν
      have hEvenSumList :
          (List.map (fun a : EvenIdx[d] =>
            (ν.1 a) • (2 - (d a.1 : ℤ), (d a.1 : ZMod 2)))
            (Finset.sort ν.1.support)).sum =
          ((ν.1.sum fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))), 0) := by
        have hEvenPoint : ∀ a : EvenIdx[d],
            (ν.1 a) • (2 - (d a.1 : ℤ), (d a.1 : ZMod 2)) =
              ((ν.1 a : ℤ) * (2 - (d a.1 : ℤ)), (0 : ZMod 2)) := by
          intro a
          apply Prod.ext
          · simp [nsmul_eq_mul]
          · simp [hparZero a]
        have hPairSum : ∀ L : List (EvenIdx[d]),
            (L.map (fun a : EvenIdx[d] =>
              ((ν.1 a : ℤ) * (2 - (d a.1 : ℤ)), (0 : ZMod 2)))).sum =
              (((L.map (fun a : EvenIdx[d] =>
                (ν.1 a : ℤ) * (2 - (d a.1 : ℤ)))).sum), 0) := by
          intro L
          induction L with
          | nil => apply Prod.ext <;> simp
          | cons a L ih => simp [ih, add_assoc]
        have hmap : List.map (fun a : EvenIdx[d] =>
              (ν.1 a) • (2 - (d a.1 : ℤ), (d a.1 : ZMod 2)))
              (Finset.sort ν.1.support) =
            List.map (fun a : EvenIdx[d] =>
              ((ν.1 a : ℤ) * (2 - (d a.1 : ℤ)), (0 : ZMod 2)))
              (Finset.sort ν.1.support) := by
          apply List.map_congr_left
          intro a ha
          exact hEvenPoint a
        rw [hmap, hPairSum]
        congr 1
        rw [Finsupp.sum]
        rw [Finset.sum_eq_multiset_sum]
        rw [← Multiset.sum_map_sort (r := fun a b : EvenIdx[d] => a ≤ b)
          (fun a : EvenIdx[d] => (ν.1 a : ℤ) * (2 - (d a.1 : ℤ)))
          ν.1.support.val]
        rfl
      have hOddSumList :
          (List.map (fun a : OddIdx[d] =>
            (2 - (d a.1 : ℤ), (d a.1 : ZMod 2)))
            (Finset.sort ν.2)).sum =
          ((ν.2.sum fun a => 2 - (d a.1 : ℤ)), (ν.2.card : ZMod 2)) := by
        have hOddPoint : ∀ a : OddIdx[d],
            (2 - (d a.1 : ℤ), (d a.1 : ZMod 2)) =
              (2 - (d a.1 : ℤ), (1 : ZMod 2)) := by
          intro a
          rw [hparOne a]
        have hPairSum : ∀ L : List (OddIdx[d]),
            (L.map (fun a : OddIdx[d] =>
              (2 - (d a.1 : ℤ), (1 : ZMod 2)))).sum =
              (((L.map (fun a : OddIdx[d] =>
                2 - (d a.1 : ℤ))).sum), ((L.length : ℕ) : ZMod 2)) := by
          intro L
          induction L with
          | nil => apply Prod.ext <;> simp
          | cons a L ih =>
              simp [ih, Nat.cast_add, Nat.cast_one, add_comm, add_assoc]
        have hmap : List.map (fun a : OddIdx[d] =>
              (2 - (d a.1 : ℤ), (d a.1 : ZMod 2)))
              (Finset.sort ν.2) =
            List.map (fun a : OddIdx[d] =>
              (2 - (d a.1 : ℤ), (1 : ZMod 2)))
              (Finset.sort ν.2) := by
          apply List.map_congr_left
          intro a ha
          exact hOddPoint a
        rw [hmap, hPairSum, Finset.length_sort]
        congr 1
        rw [Finset.sum_eq_multiset_sum]
        rw [← Multiset.sum_map_sort (r := fun a b : OddIdx[d] => a ≤ b)
          (fun a : OddIdx[d] => 2 - (d a.1 : ℤ)) ν.2.val]
        rfl
      have hEvenMem := SetLike.list_prod_map_mem_graded (A := stE.1)
        (Finset.sort ν.1.support)
        (fun a : EvenIdx[d] => (ν.1 a) • (2 - (d a.1 : ℤ), (d a.1 : ZMod 2)))
        (fun a : EvenIdx[d] => (imgBulk a.1) ^ (ν.1 a))
        (fun a ha => SetLike.pow_mem_graded (ν.1 a) (himg_mem a.1))
      rw [hEvenSumList] at hEvenMem
      have hOddMem := SetLike.list_prod_map_mem_graded (A := stE.1)
        (Finset.sort ν.2)
        (fun a : OddIdx[d] => (2 - (d a.1 : ℤ), (d a.1 : ZMod 2)))
        (fun a : OddIdx[d] => imgBulk a.1)
        (fun a ha => himg_mem a.1)
      rw [hOddSumList] at hOddMem
      have hm := SetLike.mul_mem_graded hEvenMem hOddMem
      have hidx :
          ((ν.1.sum fun a n => (n : ℤ) * (2 - (d a.1 : ℤ))), (0 : ZMod 2)) +
            ((ν.2.sum fun a => 2 - (d a.1 : ℤ)), (ν.2.card : ZMod 2)) =
          CountableSuperPolynomialAlgebra.monomialBidegree d ν := by
        rw [CountableSuperPolynomialAlgebra.monomialBidegree_def]
        apply Prod.ext
        · simp
        · simp
      rw [hidx] at hm
      exact hm
    have hσ_term : σ (termD (β, ν) (s (β, ν))) =
        Scal[E, s (β, ν)] * Curve[E, β] * Word[(fun a => imgBulk a), ν] := by
      dsimp [termD, imgBulk]
      rw [map_mul, map_mul, hσ_scal, hσ_curve, hσ_word ν]
    have hword_base := SetLike.mul_mem_graded hbase_mem (hword_mem ν)
    have hidx_final :
        ((kdeg + f β, (0 : ZMod 2)) +
            (CountableSuperPolynomialAlgebra.monomialBidegree d ν)) = (W, q) := by
      have h1 : kdeg + f β + (CountableSuperPolynomialAlgebra.monomialBidegree d ν).1 = W := by
        dsimp [kdeg]
        ring
      apply Prod.ext
      · simpa using h1
      · simpa using hν_par
    rw [hσ_term]
    simpa [hidx_final] using hword_base
  have hσ_y_low_mem : σ y_low ∈ stE.1 (W, q) := by
    dsimp [y_low]
    rw [map_sum]
    refine Submodule.sum_mem _ fun t ht => ?_
    by_cases hPt : P t
    · simp only [if_pos hPt]
      exact hσ_term_mem t ht hPt
    · simp only [if_neg hPt, map_zero]
      exact Submodule.zero_mem _
  have coeff_cond : ∀ (w : ℤ) (qq : ZMod 2) (y : coneBulkCompletedAlgebra E),
      y ∈ stE.1 (w, qq) →
      ∀ (c : M) (mb : BulkIdx[t]) (j : ℕ) (k : ℤ),
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 j k
          (coneBulkCoefficient E c mb (eE y)) ≠ 0 →
        2 * (j : ℤ) + k * du + f c +
          (CountableSuperPolynomialAlgebra.monomialBidegree t mb).1 = w ∧
        (CountableSuperPolynomialAlgebra.monomialBidegree t mb).2 = qq := by
    intro w qq y hy c mb j k hne
    have hcomp : ∀ u, u ≠ w →
        degreewiseCompletionComponent E.quotData (eE y) u = 0 :=
      ((hEactual.1 w qq y).mp hy).1
    have hpar : y ∈ stE.2.2.2.1 qq :=
      (hEactual.2.1 qq y).mpr ((hEactual.1 w qq y).mp hy).2
    have hparity : (CountableSuperPolynomialAlgebra.monomialBidegree t mb).2 = qq := by
      by_contra hbad
      have hmb : ((mb.2.card : ℕ) : ZMod 2) ≠ qq := by
        simpa [CountableSuperPolynomialAlgebra.monomialBidegree] using hbad
      have hzero := coneBulkCoefficient_eq_zero_of_mem_parity E eE stE.1
        stE.2.2.2.1 stE.2.2.2.2.2 hEactual hpar c mb hmb
      exact hne (by rw [hzero, map_zero])
    have hmem : coneBulkCoefficient E c mb (eE y) ∈
        laur.2.2.2.1 (w - f c -
          (CountableSuperPolynomialAlgebra.monomialBidegree t mb).1) :=
      coneBulkCoefficient_mem_of_degree E w (eE y) hcomp c mb
    have hdeg : 2 * (j : ℤ) + k * du + f c +
        (CountableSuperPolynomialAlgebra.monomialBidegree t mb).1 = w := by
      by_contra hneq
      have hne' : w - f c -
            (CountableSuperPolynomialAlgebra.monomialBidegree t mb).1 ≠
          (j : ℤ) * 2 + k * du := by
        intro h
        apply hneq
        linarith
      let p0 := laur.2.2.2.2
      let w' := w - f c - (CountableSuperPolynomialAlgebra.monomialBidegree t mb).1
      have hz := LaurentCompletionPresentation.coefficient_eq_zero p0 j k w'
        ((LaurentCompletionPresentation.degreeEquiv p0 w').symm ⟨_, hmem⟩) hne'
      rw [LinearEquiv.apply_symm_apply] at hz
      exact hne hz
    exact ⟨hdeg, hparity⟩
  have hne' : LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
      (coneBulkCoefficient E c mb (σ y_low)) ≠ 0 := by
    intro hzero
    apply hne
    rw [hcoeff_eq, hzero]
  have hcond := coeff_cond W q (σ y_low) hσ_y_low_mem c mb p n hne'
  refine ⟨hcond.1, ?_⟩
  have hbid : (CountableSuperPolynomialAlgebra.monomialBidegree t mb).2 =
      (mb.2.card : ZMod 2) := by
    simpa using congrArg Prod.snd
      (CountableSuperPolynomialAlgebra.monomialBidegree_def t mb)
  exact hbid.symm.trans hcond.2

end HodgeAtoms
