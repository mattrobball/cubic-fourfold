module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import Mathlib.Analysis.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coordinate_series.laurent_derivation_rigidity
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.RingTheory.MvPolynomial.Basic

public section

open scoped Classical TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- Raw tensor step: a complex-linear map `D` from the raw cone-bulk tensor algebra
`(laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] (MvPolynomial (even bulk) ℂ ⊗[ℂ]
ExteriorAlgebra ℂ (odd bulk))` to the Laurent scalars satisfying the product rule
relative to `coneBulkConstantTerm` and killing the two raw generators `(z ⊗ 1) ⊗ 1`
and `(a ⊗ 1) ⊗ 1` also kills every pure Laurent scalar tensor `(s ⊗ 1) ⊗ 1`. Proved by
restricting `D` to the scalar copy `s ↦ (s ⊗ 1) ⊗ 1` and applying Laurent scalar
rigidity. This is the algebraic core of the `hDscalar` step of
`HodgeAtoms.evaluatedBulkDerivative_canonicalLaurentScalar_eq_zero`, with no completion,
carrier transport, evaluation, or operators involved. -/
@[blueprint "HodgeAtoms.rawDerivation_canonicalLaurentScalar_eq_zero"]
theorem rawDerivation_canonicalLaurentScalar_eq_zero
    (degA : ℤ) (hdegA : degA < 0) (laur : LaurentGradedCompletionData ℂ 2 degA)
    {C : Type} [AddCommMonoid C] {d : {k : ℕ // 0 < k} → ℕ} :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (D : ((laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) →ₗ[ℂ] laur.1),
      (∀ x y, D (x * y) = coneBulkConstantTerm ℂ laur.1 C d x * D y +
        D x * coneBulkConstantTerm ℂ laur.1 C d y) →
      D (((LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
          (LaurentPolynomial.C Polynomial.X)) ⊗ₜ[ℂ]
        (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) = 0 →
      D (((LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
          (LaurentPolynomial.T 1)) ⊗ₜ[ℂ]
        (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))) = 0 →
      ∀ s : laur.1, D (((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))) = 0 := by
  classical
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  intro D hDmul hDz hDa
  have hctscalar : ∀ s : laur.1, coneBulkConstantTerm ℂ laur.1 C d
      (((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
          ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))) = s := by
    intro s
    rw [coneBulkConstantTerm_tmul]
    simp [Algebra.TensorProduct.one_def, Module.Basis.tensorProduct_repr_tmul_apply,
      MvPolynomial.basisMonomials_repr_apply, Module.Basis.exteriorAlgebra_repr_empty]
  intro s
  let emb : laur.1 →ₗ[ℂ] (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)) :=
    ((TensorProduct.mk ℂ (laur.1 ⊗[ℂ] AddMonoidAlgebra ℂ C)
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))).flip
      (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ))).comp
      ((TensorProduct.mk ℂ laur.1 (AddMonoidAlgebra ℂ C)).flip
        (1 : AddMonoidAlgebra ℂ C))
  let Dlin : laur.1 →ₗ[ℂ] laur.1 := D.comp emb
  have hemb : ∀ t : laur.1, emb t = (((t ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
      (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ ℂ)))) := by
    intro t
    simp [emb]
  have hDlin : ∀ t : laur.1, Dlin t = D (emb t) := fun t => rfl
  have hleib : ∀ u v : laur.1, Dlin (u * v) = Dlin u * v + u * Dlin v := by
    intro u v
    have hm : emb (u * v) = emb u * emb v := by
      rw [hemb, hemb, hemb]
      simp [Algebra.TensorProduct.tmul_mul_tmul]
    rw [hDlin (u * v), hDlin u, hDlin v, hm, hDmul, hemb u, hemb v, hctscalar u, hctscalar v]
    ring
  have hdz : Dlin (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
      (LaurentPolynomial.C Polynomial.X)) = 0 := by
    rw [hDlin, hemb]
    exact hDz
  have hda : Dlin (LaurentCompletionPresentation.polynomialMap laur.2.2.2.2
      (LaurentPolynomial.T 1)) = 0 := by
    rw [hDlin, hemb]
    exact hDa
  rw [← hemb, ← hDlin]
  exact laurentDerivation_eq_zero_of_kills_z_a degA hdegA laur Dlin hleib hdz hda s

end HodgeAtoms
