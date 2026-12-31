module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
public import Mathlib.Algebra.Polynomial.Laurent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_cone_bulk_coefficient_canonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

public section

open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIdx[" d "]" => (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]
local notation "Bulk[" C "," d "]" => MvPolynomial EvenIdx[d] C ⊗[C]
  ExteriorAlgebra C (OddIdx[d] →₀ C)

/-- The monomial `AddMonoidAlgebra.single k (Polynomial.C c)` under the polynomial map of an
arbitrary graded Laurent completion over a commutative ring `C` has the scalar coefficient `c` in
bidegree `(0, k)` and vanishes in every other bidegree. The commutative-ring generalisation of
`laurentMono_spec`. -/
theorem laurentMono_spec_commRing {C : Type} [CommRing C] {du : ℤ}
    {S : Type} [CommRing S] [Algebra C S] {GS : ℤ → Submodule C S}
    (pres : LaurentCompletionPresentation C 2 du S GS) (k : ℤ) (c : C) :
    let s : S := pres.polynomialMap (AddMonoidAlgebra.single k (Polynomial.C c))
    s ∈ GS (k * du) ∧
    ∀ (z : ℕ) (k' : ℤ), pres.coefficient z k' s = if z = 0 ∧ k' = k then c else 0 := by
  let poly : LaurentPolynomial (Polynomial C) := AddMonoidAlgebra.single k (Polynomial.C c)
  have hpoly_coeff : ∀ (k' : ℤ) (j : ℕ),
      (poly.coeff k').coeff j = if k = k' ∧ j = 0 then c else 0 := by
    intro k' j
    dsimp only [poly]
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases hk : k = k'
    · subst hk
      simp only [↓reduceIte, true_and]
      by_cases hj : j = 0
      · subst hj; simp
      · rw [ite_eq_right hj, Polynomial.coeff_C_of_ne_zero hj]
    · simp only [hk, false_and, ↓reduceIte, Polynomial.coeff_zero]
  have hpoly_mem : ∀ (k' : ℤ) (j : ℕ),
      (poly.coeff k').coeff j ≠ 0 → (j : ℤ) * 2 + k' * du = k * du := by
    intro k' j hne
    rw [hpoly_coeff] at hne
    split_ifs at hne with h
    · rw [h.1, h.2]; ring
    · exact absurd rfl hne
  constructor
  · change pres.polynomialMap poly ∈ GS (k * du)
    rw [pres.polynomialMap_eq (k * du) ⟨poly, hpoly_mem⟩]
    exact (pres.degreeEquiv (k * du) _).2
  · intro z k'
    by_cases hw : k * du = (z : ℤ) * 2 + k' * du
    · have hmem' : ∀ (k'' : ℤ) (j : ℕ), (poly.coeff k'').coeff j ≠ 0 →
          (j : ℤ) * 2 + k'' * du = (z : ℤ) * 2 + k' * du :=
        fun k'' j hne => (hpoly_mem k'' j hne).trans hw
      rw [pres.polynomialMap_eq ((z : ℤ) * 2 + k' * du) ⟨poly, hmem'⟩,
        pres.coefficient_eq z k' _ ⟨poly, hmem'⟩
          (TauCeti.ModuleTower.coe_toLimQuotients_apply _ _ _ _)]
      change (poly.coeff k').coeff z = _
      rw [hpoly_coeff]
      by_cases hz : z = 0 <;> by_cases hk : k' = k
      · simp [hz, hk]
      · simp [hz, hk, Ne.symm hk]
      · simp [hz, hk]
      · simp [hz, hk]
    · rw [pres.polynomialMap_eq (k * du) ⟨poly, hpoly_mem⟩,
        pres.coefficient_eq_zero z k' (k * du) _ hw]
      exact (ite_eq_right fun h => hw (by rw [h.1, h.2]; ring)).symm

/-- The unit of the bulk superpolynomial algebra is the `(0, ∅)` monomial in the tensor product
basis of the even MvPolynomial algebra and the odd exterior algebra. -/
theorem bulk_one_eq_tensorProduct_basis_zero {C : Type} [CommRing C]
    (d : {a : ℕ // 0 < a} → ℕ) :
    (1 : Bulk[C, d]) =
      (((MvPolynomial.basisMonomials (EvenIdx[d]) C).tensorProduct
          ((Finsupp.basisSingleOne :
            Module.Basis (OddIdx[d]) C (OddIdx[d] →₀ C))).ExteriorAlgebra) (0, ∅)) := by
  have hmv : (MvPolynomial.basisMonomials (EvenIdx[d]) C) 0 = 1 := by
    rw [MvPolynomial.coe_basisMonomials]
    change MvPolynomial.monomial (0 : EvenIdx[d] →₀ ℕ) (1 : C) = 1
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_1]
  have hext : ((Finsupp.basisSingleOne :
      Module.Basis (OddIdx[d]) C (OddIdx[d] →₀ C)).ExteriorAlgebra) (∅ : Finset (OddIdx[d])) =
      1 := by
    rw [ExteriorAlgebra.basis_apply_ofCard
      (b := (Finsupp.basisSingleOne :
        Module.Basis (OddIdx[d]) C (OddIdx[d] →₀ C)))
      (s := (∅ : Finset (OddIdx[d]))) (n := 0) (by simp)]
    exact ExteriorAlgebra.ιMulti_zero_apply _
  rw [Algebra.TensorProduct.one_def, Module.Basis.tensorProduct_apply, hmv, hext]

/-- The `(z, k)`-coefficient of the image under the cone-bulk completion of the monomial
`T n ⊗ single q ⊗ 1`, read through the presented Laurent completion `laur`, equals `1` exactly
when the bulk monomial is trivial, `q` is the distinguished class, `z = 0` and `k = n`, and is
`0` otherwise. General over a commutative ring `C`. -/
theorem monomial_coefficient {C : Type} [CommRing C] {du : ℤ}
    (laur : LaurentGradedCompletionData C 2 du)
    {M : Type} [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData C inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt d)
    (q b : M) (n : ℤ) (nu : BulkIdx[d]) (z : ℕ) (k : ℤ) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra C laur.1 := laur.2.2.1
    letI : Ring (laur.1 ⊗[C] AddMonoidAlgebra C M) := Algebra.TensorProduct.instRing
    letI : Algebra C (laur.1 ⊗[C] AddMonoidAlgebra C M) := Algebra.TensorProduct.instAlgebra
    letI : Ring (Bulk[C, d]) := Algebra.TensorProduct.instRing
    letI : Algebra C (Bulk[C, d]) := Algebra.TensorProduct.instAlgebra
    letI : Ring ((laur.1 ⊗[C] AddMonoidAlgebra C M) ⊗[C] Bulk[C, d]) :=
      Algebra.TensorProduct.instRing
    letI : Algebra C ((laur.1 ⊗[C] AddMonoidAlgebra C M) ⊗[C] Bulk[C, d]) :=
      Algebra.TensorProduct.instAlgebra
    laur.presentation.coefficient z k
      (coneBulkCoefficient data b nu
        (degreewiseCompletionCanonicalMap data.quotData
          ((laur.presentation.polynomialMap (LaurentPolynomial.T n) ⊗ₜ[C]
            AddMonoidAlgebra.single q (1 : C)) ⊗ₜ[C] 1))) =
      if (0, ∅) = nu ∧ q = b ∧ z = 0 ∧ k = n then (1 : C) else 0 := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra C laur.1 := laur.2.2.1
  letI : Ring (laur.1 ⊗[C] AddMonoidAlgebra C M) := Algebra.TensorProduct.instRing
  letI : Algebra C (laur.1 ⊗[C] AddMonoidAlgebra C M) := Algebra.TensorProduct.instAlgebra
  letI : Ring (Bulk[C, d]) := Algebra.TensorProduct.instRing
  letI : Algebra C (Bulk[C, d]) := Algebra.TensorProduct.instAlgebra
  letI : Ring ((laur.1 ⊗[C] AddMonoidAlgebra C M) ⊗[C] Bulk[C, d]) :=
    Algebra.TensorProduct.instRing
  letI : Algebra C ((laur.1 ⊗[C] AddMonoidAlgebra C M) ⊗[C] Bulk[C, d]) :=
    Algebra.TensorProduct.instAlgebra
  have hPcoeff : ∀ z k,
      laur.presentation.coefficient z k
        (laur.presentation.polynomialMap (LaurentPolynomial.T n)) =
        if z = 0 ∧ k = n then (1 : C) else 0 := by
    intro z k
    have hT' : (LaurentPolynomial.T n : LaurentPolynomial (Polynomial C)) =
        AddMonoidAlgebra.single n (Polynomial.C (1 : C)) := by
      change AddMonoidAlgebra.single n (1 : Polynomial C) =
        AddMonoidAlgebra.single n (Polynomial.C (1 : C))
      rw [Polynomial.C_1]
    rw [hT']
    exact (laurentMono_spec_commRing laur.presentation n (1 : C)).2 z k
  rw [finiteConeBulkCoefficientCanonical (data := data) b nu _]
  have hRHS1 : coneTensorCoefficient (R := C) (S := laur.1) (M := M) d b nu
      (((laur.presentation.polynomialMap (LaurentPolynomial.T n) ⊗ₜ[C]
        AddMonoidAlgebra.single q (1 : C)) ⊗ₜ[C] 1)) =
      if (0, ∅) = nu ∧ q = b then
        laur.presentation.polynomialMap (LaurentPolynomial.T n) else 0 := by
    rw [bulk_one_eq_tensorProduct_basis_zero d, coneTensorCoefficient_tmul]
    simp only [Module.Basis.repr_self, Finsupp.single_apply,
      AddMonoidAlgebra.coeff_single]
    by_cases hν : nu = (0, ∅)
    · by_cases hq' : b = q
      · have hP : (0, ∅) = nu ∧ q = b := ⟨hν.symm, hq'.symm⟩
        rw [if_pos hP]
        simp [hν, hq']
      · have hP : ¬ ((0, ∅) = nu ∧ q = b) := fun h => hq' (h.2.symm)
        rw [if_neg hP]
        have hq'' : q ≠ b := fun h => hq' h.symm
        simp [hν, hq'']
    · have hν' : (0, ∅) ≠ nu := fun h => hν h.symm
      by_cases hq' : b = q
      · have hP : ¬ ((0, ∅) = nu ∧ q = b) := fun h => hν' h.1
        rw [if_neg hP]
        simp [hν', hq']
      · have hP : ¬ ((0, ∅) = nu ∧ q = b) := fun h => hν' h.1
        rw [if_neg hP]
        have hq'' : q ≠ b := fun h => hq' h.symm
        simp [hν', hq', hq'']
  rw [hRHS1]
  have hstep : laur.presentation.coefficient z k
      (if (0, ∅) = nu ∧ q = b then
        laur.presentation.polynomialMap (LaurentPolynomial.T n) else 0) =
      if (0, ∅) = nu ∧ q = b then
        (if z = 0 ∧ k = n then (1 : C) else 0) else 0 := by
    by_cases hP : (0, ∅) = nu ∧ q = b
    · rw [if_pos hP, if_pos hP]
      exact hPcoeff z k
    · rw [if_neg hP, if_neg hP]
      exact map_zero _
  rw [hstep]
  by_cases hP : (0, ∅) = nu ∧ q = b
  · rw [if_pos hP]
    by_cases hzk : z = 0 ∧ k = n
    · rw [if_pos hzk]
      have hcond : (0, ∅) = nu ∧ q = b ∧ z = 0 ∧ k = n := ⟨hP.1, hP.2, hzk.1, hzk.2⟩
      rw [if_pos hcond]
    · rw [if_neg hzk]
      have hcond : ¬ ((0, ∅) = nu ∧ q = b ∧ z = 0 ∧ k = n) := by
        intro h
        exact hzk ⟨h.2.2.1, h.2.2.2⟩
      rw [if_neg hcond]
  · rw [if_neg hP]
    have hcond : ¬ ((0, ∅) = nu ∧ q = b ∧ z = 0 ∧ k = n) := by
      intro h
      exact hP ⟨h.1, h.2.1⟩
    rw [if_neg hcond]

end HodgeAtoms
