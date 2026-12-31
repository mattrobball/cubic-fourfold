module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.cone_bulk_z_euler_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion_public.coneBulkGradedCompletion

public section

open scoped TensorProduct
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

@[blueprint "cone_bulk_z_euler_raw_grading"]
theorem coneBulkZEulerRaw_grading
    (R : Type) [CommRing R] (M : Type) [AddCommMonoid M]
    (degM : M →+ ℤ) (wt : M →+ ℝ) (hwt : ∀ c, 0 ≤ wt c)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : ConeBulkCompletionData R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)) M degM wt d)
    (hdata : data = coneBulkGradedCompletion R (Polynomial R)
      (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2))
      (AddMonoidAlgebra.gradeBy.isInternal (multiplesHom ℤ 2))
      (SetLike.one_mem_graded (AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)))
      (fun _ _ p q => SetLike.mul_mem_graded p.2 q.2) M degM wt hwt d) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let SuperPoly : Type :=
      TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
    let P : Type :=
      TensorProduct R (TensorProduct R (Polynomial R) (AddMonoidAlgebra R M)) SuperPoly
    ∀ w (x : P), x ∈ data.grading w → coneBulkZEulerRaw R M d x ∈ data.grading w := by
  classical
  intro E O SuperPoly P
  let SM : Type := TensorProduct R (Polynomial R) (AddMonoidAlgebra R M)
  letI : Ring SuperPoly := Algebra.TensorProduct.instRing
  letI : Algebra R SuperPoly := Algebra.TensorProduct.instAlgebra
  letI : Ring SM := Algebra.TensorProduct.instRing
  letI : Algebra R SM := Algebra.TensorProduct.instAlgebra
  letI : Ring P := Algebra.TensorProduct.instRing
  letI : Algebra R P := Algebra.TensorProduct.instAlgebra
  let GM : TauCeti.InternalGrading R (AddMonoidAlgebra R M) ℤ :=
    ⟨AddMonoidAlgebra.gradeBy R degM, AddMonoidAlgebra.gradeBy.isInternal degM⟩
  let GB : TauCeti.InternalGrading R SuperPoly ℤ :=
    ⟨fun w => ⨆ p : ZMod 2, CountableSuperPolynomialAlgebra.homogeneousComponent R d (w, p),
      (superPolyBulkFiltration R d).2.1⟩
  let GPoly : ℤ → Submodule R (Polynomial R) :=
    AddMonoidAlgebra.gradeBy R (multiplesHom ℤ 2)
  let eulerPoly : Derivation R (Polynomial R) (Polynomial R) :=
    Polynomial.mkDerivation R Polynomial.X
  have heulerPoly_grad :
      ∀ (w : ℤ) (p : Polynomial R), p ∈ GPoly w → eulerPoly p ∈ GPoly w := by
    intro w p hp n hn
    cases n with
    | zero =>
        have : (eulerPoly p).coeff 0 = 0 := by
          rw [Polynomial.mkDerivation_apply, smul_eq_mul, Polynomial.coeff_mul_X_zero]
        exact False.elim ((Finsupp.mem_support_iff.mp hn) this)
    | succ k =>
        have hp_ne : p.coeff (k + 1) ≠ 0 := by
          intro hzero
          apply Finsupp.mem_support_iff.mp hn
          rw [Polynomial.mkDerivation_apply, smul_eq_mul, Polynomial.coeff_mul_X,
            Polynomial.coeff_derivative, hzero, zero_mul]
        exact hp (k + 1) (Finsupp.mem_support_iff.mpr hp_ne)
  intro w x hx
  obtain ⟨hS_int, hgrad_eq⟩ := data.grading_eq
  rw [hgrad_eq] at hx ⊢
  let GS_ig : TauCeti.InternalGrading R (Polynomial R) ℤ := ⟨GPoly, hS_int⟩
  let GSM := TauCeti.InternalGrading.tensorProduct GS_ig GM
  refine GSM.tensorProduct_piece_le_of_add_eq GB
    (C := ((GSM.tensorProduct GB).piece w).comap (coneBulkZEulerRaw R M d))
    (fun u₁ u₂ hu sm hsm b hb => ?_) hx
  refine GS_ig.tensorProduct_piece_le_of_add_eq GM
    (C := ((GSM.tensorProduct GB).piece w).comap
      ((coneBulkZEulerRaw R M d).comp ((TensorProduct.mk R SM SuperPoly).flip b)))
    (fun v₁ v₂ hv s hs m hm => ?_) hsm
  change coneBulkZEulerRaw R M d ((s ⊗ₜ[R] m) ⊗ₜ[R] b) ∈
    (GSM.tensorProduct GB).piece w
  rw [coneBulkZEulerRaw_eq, polynomialTensorEuler_apply]
  rw [← hu]
  refine TauCeti.InternalGrading.tmul_mem_tensorProduct GSM GB ?_ hb
  rw [← hv]
  exact TauCeti.InternalGrading.tmul_mem_tensorProduct GS_ig GM
    (heulerPoly_grad v₁ s hs) hm

end HodgeAtoms
