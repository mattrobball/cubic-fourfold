module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Finite-product scalar extension: if component scalar-extension equivalences
`ℂ ⊗[ℚ] X ≃ XC`, `ℂ ⊗[ℚ] Z i ≃ ZC i` and `ℂ ⊗[ℚ] B ≃ BC`, a rational linear
equivalence `eQ : (X × ∀ i, Z i) ≃ B`, and a complex linear block map `F` agree
after applying the component equivalences to `1 ⊗ₜ` factors and `κB` to
`1 ⊗ₜ eQ`, then `F` is bijective. The index `I` is finite (only the factors
present in the product occur); there are no inactive factors. -/
@[blueprint "finite_product_scalar_extension_bijective"]
theorem finiteProductScalarExtension_bijective
    {I : Type*} [Finite I]
    {XQ XC BQ BC : Type*}
    [AddCommGroup XQ] [Module ℚ XQ] [AddCommGroup XC] [Module ℂ XC]
    [AddCommGroup BQ] [Module ℚ BQ] [AddCommGroup BC] [Module ℂ BC]
    {ZQ : I → Type*} {ZC : I → Type*}
    [∀ i, AddCommGroup (ZQ i)] [∀ i, Module ℚ (ZQ i)]
    [∀ i, AddCommGroup (ZC i)] [∀ i, Module ℂ (ZC i)]
    (κX : ℂ ⊗[ℚ] XQ ≃ₗ[ℂ] XC)
    (κZ : ∀ i, ℂ ⊗[ℚ] ZQ i ≃ₗ[ℂ] ZC i)
    (κB : ℂ ⊗[ℚ] BQ ≃ₗ[ℂ] BC)
    (eQ : (XQ × ∀ i, ZQ i) ≃ₗ[ℚ] BQ)
    (F : (XC × ∀ i, ZC i) →ₗ[ℂ] BC)
    (hsquare : ∀ (x : XQ) (z : ∀ i, ZQ i),
      F (κX (1 ⊗ₜ[ℚ] x), fun i => κZ i (1 ⊗ₜ[ℚ] z i)) =
        κB (1 ⊗ₜ[ℚ] eQ (x, z))) :
    Function.Bijective F := by
  classical
  let : Fintype I := Fintype.ofFinite I
  -- The componentwise scalar-extension equivalence of the rational domain.
  let E1 : ℂ ⊗[ℚ] (XQ × ∀ i, ZQ i) ≃ₗ[ℂ] (ℂ ⊗[ℚ] XQ) × ∀ i, ℂ ⊗[ℚ] ZQ i :=
    (TensorProduct.prodRight ℚ ℂ ℂ XQ (∀ i, ZQ i)).trans
      (LinearEquiv.prodCongr (LinearEquiv.refl ℂ _)
        (TensorProduct.piRight ℚ ℂ ℂ ZQ))
  let Ecomp : ((ℂ ⊗[ℚ] XQ) × ∀ i, ℂ ⊗[ℚ] ZQ i) ≃ₗ[ℂ] (XC × ∀ i, ZC i) :=
    LinearEquiv.prodCongr κX (LinearEquiv.piCongrRight κZ)
  let E : ℂ ⊗[ℚ] (XQ × ∀ i, ZQ i) ≃ₗ[ℂ] (XC × ∀ i, ZC i) := E1.trans Ecomp
  -- The scalar extension of `eQ`, followed by `κB`.
  let T : ℂ ⊗[ℚ] (XQ × ∀ i, ZQ i) ≃ₗ[ℂ] BC :=
    (eQ.baseChange ℚ ℂ _ _).trans κB
  -- `F ∘ E = T`: check on pure tensors, then extend by linearity.
  have hEq : ∀ y : ℂ ⊗[ℚ] (XQ × ∀ i, ZQ i), F (E y) = T y := by
    intro y
    induction y using TensorProduct.inductionOn with
    | tmul c yz =>
      obtain ⟨x, z⟩ := yz
      have hX : κX (c ⊗ₜ[ℚ] x) = c • κX (1 ⊗ₜ[ℚ] x) := by
        have h1 : c ⊗ₜ[ℚ] x = c • ((1 : ℂ) ⊗ₜ[ℚ] x) := by
          simp [TensorProduct.smul_tmul', smul_eq_mul]
        rw [h1, map_smul]
      have hB : κB (c ⊗ₜ[ℚ] eQ (x, z)) = c • κB (1 ⊗ₜ[ℚ] eQ (x, z)) := by
        have h1 : c ⊗ₜ[ℚ] eQ (x, z) = c • ((1 : ℂ) ⊗ₜ[ℚ] eQ (x, z)) := by
          simp [TensorProduct.smul_tmul', smul_eq_mul]
        rw [h1, map_smul]
      have hz : ∀ i, κZ i (c ⊗ₜ[ℚ] z i) = c • κZ i (1 ⊗ₜ[ℚ] z i) := by
        intro i
        have h1 : c ⊗ₜ[ℚ] z i = c • ((1 : ℂ) ⊗ₜ[ℚ] z i) := by
          simp [TensorProduct.smul_tmul', smul_eq_mul]
        rw [h1, map_smul]
      have hE : E (c ⊗ₜ[ℚ] (x, z)) =
          (κX (c ⊗ₜ[ℚ] x), fun i => κZ i (c ⊗ₜ[ℚ] z i)) := by
        ext <;> simp [E, E1, Ecomp]
      have hT : T (c ⊗ₜ[ℚ] (x, z)) = κB (c ⊗ₜ[ℚ] eQ (x, z)) := by
        simp [T]
      rw [hE, hT, hX, hB]
      have hprod : (c • κX (1 ⊗ₜ[ℚ] x), fun i => c • κZ i (1 ⊗ₜ[ℚ] z i)) =
          c • (κX (1 ⊗ₜ[ℚ] x), fun i => κZ i (1 ⊗ₜ[ℚ] z i)) := by
        ext <;> rfl
      rw [show (fun i => κZ i (c ⊗ₜ[ℚ] z i)) =
          fun i => c • κZ i (1 ⊗ₜ[ℚ] z i) from funext hz]
      rw [hprod, map_smul, hsquare x z]
    | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]
  -- Hence `F` is the composite equivalence `E.symm.trans T`.
  have hfun : (F : (XC × ∀ i, ZC i) → BC) = ((E.symm.trans T) : (XC × ∀ i, ZC i) → BC) := by
    funext v
    have h := hEq (E.symm v)
    rw [LinearEquiv.apply_symm_apply] at h
    rw [h]
    simp
  rw [hfun]
  exact (E.symm.trans T).bijective

end HodgeAtoms
