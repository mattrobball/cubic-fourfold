module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.formal_inversion.coneBulkConstantTerm_mul
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.RingTheory.MvPolynomial.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Hom

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

/-- The raw cone-bulk constant-term map is the linear map underlying an
`R`-algebra homomorphism to `S`, when the curve weight is positive off `0`. -/
theorem coneBulkConstantTerm_exists_algHom
    (R : Type) [CommRing R] (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommMonoid M] (wt : M →+ ℝ)
    (hwt : ∀ q : M, q ≠ 0 → 0 < wt q)
    (d : {a : ℕ // 0 < a} → ℕ) :
    ∃ f : ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
          ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) →ₐ[R] S,
      f.toLinearMap = coneBulkConstantTerm R S M d := by
  have hone : coneBulkConstantTerm R S M d
      (1 : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
          ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) = 1 := by
    have h1eq : (1 : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
        (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
          ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) =
        ((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
          (1 : MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
            ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R)) := by
      simp [Algebra.TensorProduct.one_def]
    rw [h1eq, coneBulkConstantTerm_tmul, Algebra.TensorProduct.one_def]
    simp [Module.Basis.tensorProduct_repr_tmul_apply,
      Module.Basis.exteriorAlgebra_repr_empty,
      MvPolynomial.basisMonomials_repr_apply]
  exact ⟨AlgHom.ofLinearMap (coneBulkConstantTerm R S M d) hone
    (coneBulkConstantTerm_mul R S M wt hwt d),
    AlgHom.toLinearMap_ofLinearMap _ _ _⟩

end HodgeAtoms.BlowupCoefficientRings
