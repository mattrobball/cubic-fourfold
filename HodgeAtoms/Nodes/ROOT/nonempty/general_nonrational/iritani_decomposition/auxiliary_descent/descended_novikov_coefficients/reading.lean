module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.level
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.homogeneousComponent
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.MonoidAlgebra.Grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api

public section

open scoped Classical TensorProduct DirectSum

namespace HodgeAtoms

open BlowupCoefficientRings

set_option quotPrecheck false

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "BulkBasis[" K ", " deg "]" =>
  ((MvPolynomial.basisMonomials EvenIdx[deg] K).tensorProduct
    (Finsupp.basisSingleOne (R := K) (ι := OddIdx[deg])).ExteriorAlgebra)

/-- A permutation of an empty index set has sign one. -/
theorem perm_sign_eq_one_of_card_eq_zero {n : ℕ} (h : n = 0) (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = 1 := by
  subst h
  rw [Subsingleton.elim σ 1, map_one]

/-- A monomial with no bulk variable is homogeneous of the sum of the degrees of its
coefficient and of its curve class. -/
theorem coneBulkMonomial_empty_mem_grading
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) (a : S) (m : M) (v : ℤ) (ha : a ∈ GS v) :
    (a ⊗ₜ[R] AddMonoidAlgebra.single m (1 : R)) ⊗ₜ[R] BulkBasis[R, d] (0, ∅) ∈
      data.grading (v + degM m) := by
  have hB : BulkBasis[R, d] (0, ∅) ∈
      ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (0, p) := by
    refine Submodule.mem_iSup_of_mem 0 ?_
    rw [CountableSuperPolynomialAlgebra.homogeneousComponent_def]
    refine Submodule.subset_span ⟨(0, ∅), ?_, rfl⟩
    show CountableSuperPolynomialAlgebra.monomialBidegree d (0, ∅) = (0, 0)
    rw [CountableSuperPolynomialAlgebra.monomialBidegree_def]
    simp
  have hm : AddMonoidAlgebra.single m (1 : R) ∈ AddMonoidAlgebra.gradeBy R degM (degM m) :=
    AddMonoidAlgebra.single_mem_gradeBy _ _ _
  obtain ⟨hS, hG⟩ := data.grading_eq
  have key := TauCeti.InternalGrading.tmul_mem_tensorProduct
    (TauCeti.InternalGrading.tensorProduct (R := R) ⟨GS, hS⟩
      ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩)
    ⟨fun w => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p),
      (superPolyBulkFiltration R d).2.1⟩
    (TauCeti.InternalGrading.tmul_mem_tensorProduct (R := R) ⟨GS, hS⟩
      ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩ ha hm) hB
  rw [add_zero] at key
  rw [hG]
  exact key

/-- If an element of a cone-bulk completion is, in every homogeneous quotient, eventually the
finite sum of a family of weighted monomials, and only the monomials of the sub-family `e`
(which have no bulk variable) have a nonzero weight, then one of its coefficients is the sum
of the matching coefficients over that sub-family. -/
theorem coneBulkCoefficient_eq_finsum_of_eventual
    {S : Type} [CommRing S] [Algebra ℂ S] {GS : ℤ → Submodule ℂ S}
    {C : Type} [AddCommMonoid C] {degC : C →+ ℤ} {wt : C →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (tgt : ConeBulkCompletionData ℂ S GS C degC wt d)
    (y : degreewiseBulkCoordinateCompletion tgt.quotData)
    {I D : Type*} (c : I → ℂ) (mon : I → (S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[ℂ, d])
    (hlim : ∀ (w : ℤ) (N : ℕ), ∃ s : Finset I, ∀ t : Finset I, s ⊆ t →
      (tgt.quotData.quotientTower w).limπ N (degreewiseCompletionComponent tgt.quotData y w) =
        (tgt.quotData.quotientTower w).limπ N (degreewiseCompletionComponent tgt.quotData
          (degreewiseCompletionCanonicalMap tgt.quotData (∑ i ∈ t, c i • mon i)) w))
    (e : D → I) (he : Function.Injective e) (hc : ∀ i, i ∉ Set.range e → c i = 0)
    (a : D → S) (b : D → C)
    (hmon : ∀ δ, mon (e δ) =
      (a δ ⊗ₜ[ℂ] AddMonoidAlgebra.single (b δ) (1 : ℂ)) ⊗ₜ[ℂ] BulkBasis[ℂ, d] (0, ∅))
    (deg : D → ℤ) (ha : ∀ δ, a δ ∈ GS (deg δ))
    (q : C) (mb : BulkIndex[d]) (cf : S →ₗ[ℂ] ℂ) (w0 : ℤ)
    (hdeg : ∀ δ, b δ = q → cf (a δ) ≠ 0 → deg δ + degC q = w0) :
    (Function.support fun δ => if b δ = q ∧ mb = (0, ∅) then c (e δ) * cf (a δ) else 0).Finite ∧
      cf (coneBulkCoefficient tgt q mb y) =
        ∑ᶠ δ, if b δ = q ∧ mb = (0, ∅) then c (e δ) * cf (a δ) else 0 := by
  classical
  let n := coneBulkCoefficientLevel wt q mb
  let rd := coneTensorCoefficient (R := ℂ) (S := S) (M := C) d q mb
  have hrd : ∀ z ∈ tgt.J n, rd z = 0 := coneTensorCoefficient_eq_zero_of_mem tgt q mb
  have hcrd : ∀ z ∈ tgt.J n, (cf ∘ₗ rd) z = 0 := fun z hz => by
    rw [LinearMap.comp_apply, hrd z hz, map_zero]
  have hread (δ : D) : cf (rd (c (e δ) • mon (e δ))) =
      if b δ = q ∧ mb = (0, ∅) then c (e δ) * cf (a δ) else 0 := by
    have h1 : rd (mon (e δ)) =
        ((BulkBasis[ℂ, d]).repr (BulkBasis[ℂ, d] (0, ∅)) mb) •
          ((AddMonoidAlgebra.single (b δ) (1 : ℂ)).coeff q • a δ) := by
      rw [hmon]
      exact coneTensorCoefficient_tmul d q mb _ _ _
    rw [map_smul, map_smul, h1, map_smul, map_smul, Module.Basis.repr_self,
      Finsupp.single_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hb : b δ = q <;> by_cases hmb : mb = (0, ∅)
    · rw [ite_eq_left (show (0, ∅) = mb from hmb.symm), ite_eq_left hb,
        ite_eq_left (And.intro hb hmb)]
      simp
    · rw [ite_eq_right (show ¬ (0, ∅) = mb from fun h => hmb h.symm),
        ite_eq_right (fun h : b δ = q ∧ mb = (0, ∅) => hmb h.2)]
      simp
    · rw [ite_eq_right hb, ite_eq_right (fun h : b δ = q ∧ mb = (0, ∅) => hb h.1)]
      simp
    · rw [ite_eq_right hb, ite_eq_right (fun h : b δ = q ∧ mb = (0, ∅) => hb h.1)]
      simp
  let deg' : I → ℤ := Function.extend e (fun δ => deg δ + degC (b δ)) (fun _ => 0)
  have hzero (i : I) (hi : i ∉ Set.range e) : (cf ∘ₗ rd) (c i • mon i) = 0 := by
    rw [hc i hi, zero_smul, map_zero]
  have hlift := levelLift_eq_sum_of_eventual tgt.quotData n (cf ∘ₗ rd) hcrd y
    (fun i => c i • mon i) deg' w0
    (fun i hi => by
      by_cases hr : i ∈ Set.range e
      · obtain ⟨δ, rfl⟩ := hr
        rw [LinearMap.comp_apply, hread] at hi
        split_ifs at hi with h
        · have h2 : deg' (e δ) = deg δ + degC (b δ) := he.extend_apply _ _ δ
          rw [h2, h.1]
          exact hdeg δ h.1 (right_ne_zero_of_mul hi)
        · exact absurd rfl hi
      · exact absurd (hzero i hr) hi)
    (fun i => by
      by_cases hr : i ∈ Set.range e
      · obtain ⟨δ, rfl⟩ := hr
        have h2 : deg' (e δ) = deg δ + degC (b δ) := he.extend_apply _ _ δ
        rw [h2, hmon]
        exact Submodule.smul_mem _ _
          (coneBulkMonomial_empty_mem_grading tgt (a δ) (b δ) (deg δ) (ha δ))
      · rw [hc i hr, zero_smul]
        exact zero_mem _)
    (fun w => hlim w n)
  have hsum := finsum_of_eventual_sum (cf (coneBulkCoefficient tgt q mb y))
    (fun i => (cf ∘ₗ rd) (c i • mon i)) e he hzero (by
      obtain ⟨s, hs⟩ := hlift
      refine ⟨s, fun t ht => ?_⟩
      rw [coneBulkCoefficient_eq_levelLift, ← hs t ht]
      exact (degreewiseCompletionLevelLift_comp tgt.quotData n rd hrd cf hcrd y).symm)
  simp only [LinearMap.comp_apply, hread] at hsum
  exact hsum

end HodgeAtoms
