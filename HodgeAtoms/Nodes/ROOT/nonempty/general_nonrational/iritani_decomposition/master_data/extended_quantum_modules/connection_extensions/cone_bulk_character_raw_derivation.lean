module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.connection_extensions.cone_bulk_character_core
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator

public section

open scoped TensorProduct

namespace HodgeAtoms

@[blueprint "cone_bulk_character_raw_derivation"]
theorem coneBulkCharacterRaw_derivation
    (R : Type) [CommRing R]
    (S : Type) [CommRing S] [Algebra R S]
    (M : Type) [AddCommMonoid M]
    (d : {a : ℕ // 0 < a} → ℕ) (χ : M →+ R) :
    let E : Type := {a : {n : ℕ // 0 < n} // Even (d a)}
    let O : Type := {a : {n : ℕ // 0 < n} // Odd (d a)}
    let SuperPoly : Type :=
      TensorProduct R (MvPolynomial E R) (ExteriorAlgebra R (O →₀ R))
    let P : Type :=
      TensorProduct R (TensorProduct R S (AddMonoidAlgebra R M)) SuperPoly
    let f := coneBulkCharacterRaw R S M d χ
    f 1 = 0 ∧ (∀ x y : P, f (x * y) = f x * y + x * f y) ∧
      (∀ s : S, f ((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
        (1 : SuperPoly)) = 0) ∧
      (∀ c, f (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
        (1 : SuperPoly)) =
        χ c • (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
          (1 : SuperPoly))) ∧
      (∀ i, f (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
        natBulkGenerator R d i) = 0) := by
  intro E O SuperPoly P
  letI : Ring SuperPoly := Algebra.TensorProduct.instRing
  letI : Algebra R SuperPoly := Algebra.TensorProduct.instAlgebra
  let SM : Type := TensorProduct R S (AddMonoidAlgebra R M)
  letI : Ring SM := Algebra.TensorProduct.instRing
  letI : Algebra R SM := Algebra.TensorProduct.instAlgebra
  letI : Ring P := Algebra.TensorProduct.instRing
  letI : Algebra R P := Algebra.TensorProduct.instAlgebra
  let g : SM →ₗ[R] SM := TensorProduct.map LinearMap.id
    ((AddMonoidAlgebra.weightDerivation χ : AddMonoidAlgebra R M →ₗ[R]
      AddMonoidAlgebra R M))
  let f : P →ₗ[R] P := coneBulkCharacterRaw R S M d χ
  have hD1 : AddMonoidAlgebra.weightDerivation χ (1 : AddMonoidAlgebra R M) = 0 := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.weightDerivation_single]
    simp
  have hg_apply : ∀ (s : S) (a : AddMonoidAlgebra R M),
      g (s ⊗ₜ[R] a) = s ⊗ₜ[R] (AddMonoidAlgebra.weightDerivation χ a) := by
    intro s a
    show TensorProduct.map LinearMap.id
        ((AddMonoidAlgebra.weightDerivation χ : AddMonoidAlgebra R M →ₗ[R]
          AddMonoidAlgebra R M)) (s ⊗ₜ[R] a) = _
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  have hSM : ∀ x y : SM, g (x * y) = g x * y + x * g y := by
    intro x y
    induction x using TensorProduct.inductionOn with
    | tmul s₁ a₁ =>
        induction y using TensorProduct.inductionOn with
        | tmul s₂ a₂ =>
            have hleib : AddMonoidAlgebra.weightDerivation χ (a₁ * a₂) =
                a₁ * AddMonoidAlgebra.weightDerivation χ a₂ +
                  a₂ * AddMonoidAlgebra.weightDerivation χ a₁ := by
              have h := (AddMonoidAlgebra.weightDerivation χ).leibniz a₁ a₂
              simpa [smul_eq_mul] using h
            rw [Algebra.TensorProduct.tmul_mul_tmul, hg_apply, hg_apply, hg_apply,
              hleib, TensorProduct.tmul_add,
              Algebra.TensorProduct.tmul_mul_tmul,
              Algebra.TensorProduct.tmul_mul_tmul,
              mul_comm (AddMonoidAlgebra.weightDerivation χ a₁) a₂]
            exact add_comm _ _
        | add y₁ y₂ ih₁ ih₂ =>
            rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add, mul_add]
            abel
    | add x₁ x₂ ih₁ ih₂ =>
        rw [add_mul, map_add, ih₁, ih₂, map_add, add_mul, add_mul]
        abel
  have hf_apply : ∀ (s : S) (a : AddMonoidAlgebra R M) (b : SuperPoly),
      f ((s ⊗ₜ[R] a) ⊗ₜ[R] b) =
        (s ⊗ₜ[R] (AddMonoidAlgebra.weightDerivation χ a)) ⊗ₜ[R] b := by
    intro s a b
    show coneBulkCharacterRaw R S M d χ ((s ⊗ₜ[R] a) ⊗ₜ[R] b) = _
    rw [coneBulkCharacterRaw_eq]
    simp only [TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  have hf_tmul : ∀ (u : SM) (b : SuperPoly),
      f (u ⊗ₜ[R] b) = (g u) ⊗ₜ[R] b := by
    intro u b
    induction u using TensorProduct.inductionOn with
    | tmul s a => rw [hf_apply, hg_apply]
    | add u₁ u₂ ih₁ ih₂ =>
        simp only [TensorProduct.add_tmul, map_add, ih₁, ih₂]
  have hf_mul : ∀ x y : P, f (x * y) = f x * y + x * f y := by
    intro x y
    induction x using TensorProduct.inductionOn with
    | tmul u₁ b₁ =>
        induction y using TensorProduct.inductionOn with
        | tmul u₂ b₂ =>
            rw [Algebra.TensorProduct.tmul_mul_tmul, hf_tmul, hSM, hf_tmul, hf_tmul,
              TensorProduct.add_tmul, Algebra.TensorProduct.tmul_mul_tmul,
              Algebra.TensorProduct.tmul_mul_tmul]
        | add y₁ y₂ ih₁ ih₂ =>
            rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add, mul_add]
            abel
    | add x₁ x₂ ih₁ ih₂ =>
        rw [add_mul, map_add, ih₁, ih₂, map_add, add_mul, add_mul]
        abel
  have hf_one : f (1 : P) = 0 := by
    rw [show (1 : P) = ((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
      (1 : SuperPoly) by rfl, hf_apply, hD1]
    simp
  have hs_gen : ∀ s : S,
      f ((s ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R] (1 : SuperPoly)) = 0 := by
    intro s
    rw [hf_apply, hD1]
    simp
  have hQ_gen : ∀ c,
      f (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
        (1 : SuperPoly)) =
        χ c • (((1 : S) ⊗ₜ[R] AddMonoidAlgebra.single c (1 : R)) ⊗ₜ[R]
          (1 : SuperPoly)) := by
    intro c
    rw [hf_apply, AddMonoidAlgebra.weightDerivation_single, mul_one,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      TensorProduct.smul_tmul]
    simp
  have hb_gen : ∀ i,
      f (((1 : S) ⊗ₜ[R] (1 : AddMonoidAlgebra R M)) ⊗ₜ[R]
        natBulkGenerator R d i) = 0 := by
    intro i
    rw [hf_apply, hD1]
    simp
  exact ⟨hf_one, hf_mul, hs_gen, hQ_gen, hb_gen⟩

end HodgeAtoms
