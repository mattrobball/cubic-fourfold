module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.TensorProduct.Maps

public section



namespace HodgeAtoms.SuperPolynomialNative

/-- Reindex the native super-polynomial tensor product along a degree-preserving
equivalence of linearly ordered index types. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.native_reindex"]
noncomputable def reindex {ι κ : Type*} [LinearOrder ι] [LinearOrder κ]
    {dι : ι → ℕ} {dκ : κ → ℕ} (e : ι ≃ κ)
    (hd : ∀ i, dκ (e i) = dι i) :
    TensorProduct ℂ
      (MvPolynomial {i : ι // Even (dι i)} ℂ)
      (ExteriorAlgebra ℂ ({i : ι // Odd (dι i)} →₀ ℂ)) ≃ₐ[ℂ]
    TensorProduct ℂ
      (MvPolynomial {j : κ // Even (dκ j)} ℂ)
      (ExteriorAlgebra ℂ ({j : κ // Odd (dκ j)} →₀ ℂ)) := by
  classical
  let ee : {i : ι // Even (dι i)} ≃ {j : κ // Even (dκ j)} :=
    e.subtypeEquiv (fun i => by simp [hd i])
  let eo : {i : ι // Odd (dι i)} ≃ {j : κ // Odd (dκ j)} :=
    e.subtypeEquiv (fun i => by simp [hd i])
  let fe : ({i : ι // Odd (dι i)} →₀ ℂ) ≃ₗ[ℂ]
      ({j : κ // Odd (dκ j)} →₀ ℂ) := Finsupp.domLCongr eo
  let pe : MvPolynomial {i : ι // Even (dι i)} ℂ ≃ₐ[ℂ]
      MvPolynomial {j : κ // Even (dκ j)} ℂ := MvPolynomial.renameEquiv ℂ ee
  let xe : ExteriorAlgebra ℂ ({i : ι // Odd (dι i)} →₀ ℂ) ≃ₐ[ℂ]
      ExteriorAlgebra ℂ ({j : κ // Odd (dκ j)} →₀ ℂ) :=
    AlgEquiv.ofAlgHom (ExteriorAlgebra.map fe.toLinearMap)
      (ExteriorAlgebra.map fe.symm.toLinearMap) (by
        ext x
        simp [fe]) (by
        ext x
        simp [fe])
  exact Algebra.TensorProduct.congr pe xe

end HodgeAtoms.SuperPolynomialNative
