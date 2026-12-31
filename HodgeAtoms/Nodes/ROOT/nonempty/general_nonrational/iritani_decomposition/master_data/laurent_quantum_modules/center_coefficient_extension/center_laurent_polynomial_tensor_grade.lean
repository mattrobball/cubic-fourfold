module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.homogeneousComponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree
public import TauCeti.Algebra.Module.GradedModule.TensorProduct.Basic

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- In a polynomial cone presentation, the basis tensor at `(k, c, b')` is
homogeneous of grade `k * degZ + g c + (monomialBidegree d b').1`. -/
@[blueprint "center_laurent_polynomial_tensor_grade"]
theorem centerLaurentPolynomialTensorGrade
    (R : Type) [CommRing R] (degZ : ℤ)
    (GPoly : ℤ → Submodule R (Polynomial R))
    (hGPoly : ∀ w (p : Polynomial R), p ∈ GPoly w ↔
      ∀ j : ℕ, p.coeff j ≠ 0 → (j : ℤ) * degZ = w)
    (M : Type) [AddCommMonoid M] (g : M →+ ℤ) (wt : M →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (src : ConeBulkCompletionData R (Polynomial R) GPoly M g wt d)
    (k : ℕ) (c : M)
    (b' : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) :
    (((Polynomial.X ^ k : Polynomial R) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
        ((MvPolynomial.basisMonomials {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
          (Finsupp.basisSingleOne (R := R)
            (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra) b')
      ∈ src.grading ((k : ℤ) * degZ + g c +
        (CountableSuperPolynomialAlgebra.monomialBidegree d b').1) := by
  obtain ⟨hS, hsrc⟩ := src.grading_eq
  let GSrc : TauCeti.InternalGrading R (Polynomial R) ℤ := ⟨GPoly, hS⟩
  let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R g, AddMonoidAlgebra.gradeBy.isInternal g⟩
  let GB : TauCeti.InternalGrading R
      (TensorProduct R (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R)
        (ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) ℤ :=
    ⟨fun w => ⨆ p : ZMod 2,
        CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p),
      (superPolyBulkFiltration R d).2.1⟩
  have hX : (Polynomial.X ^ k : Polynomial R) ∈ GPoly ((k : ℤ) * degZ) := by
    rw [hGPoly]
    intro j hj
    rw [Polynomial.coeff_X_pow] at hj
    by_cases h : j = k
    · subst h
      rfl
    · simp [h] at hj
  have hC : AddMonoidAlgebra.single c (1 : R) ∈ GM.piece (g c) :=
    AddMonoidAlgebra.single_mem_gradeBy (⇑g) c 1
  have hbulk : ((MvPolynomial.basisMonomials {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
        (Finsupp.basisSingleOne (R := R)
          (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra) b'
      ∈ CountableSuperPolynomialAlgebra.homogeneousComponent R d
          (CountableSuperPolynomialAlgebra.monomialBidegree d b') :=
    Submodule.subset_span ⟨b', rfl, rfl⟩
  have hB : ((MvPolynomial.basisMonomials {a : {n : ℕ // 0 < n} // Even (d a)} R).tensorProduct
        (Finsupp.basisSingleOne (R := R)
          (ι := {a : {n : ℕ // 0 < n} // Odd (d a)})).ExteriorAlgebra) b'
      ∈ GB.piece (CountableSuperPolynomialAlgebra.monomialBidegree d b').1 :=
    Submodule.mem_iSup_of_mem _ hbulk
  have hinner := GSrc.tmul_mem_tensorProduct GM hX hC
  have houter := (GSrc.tensorProduct GM).tmul_mem_tensorProduct GB hinner hB
  rw [hsrc]
  exact houter

end HodgeAtoms.BlowupCoefficientRings
