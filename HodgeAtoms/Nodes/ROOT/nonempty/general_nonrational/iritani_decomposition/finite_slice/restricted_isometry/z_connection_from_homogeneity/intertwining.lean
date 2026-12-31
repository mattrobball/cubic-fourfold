module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.columns
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.column_extension

public section
open scoped TensorProduct

namespace HodgeAtoms

/-- Bulk and divisor intertwining give grading intertwining when the two grading
operators obey the same Leibniz rule and agree with the respective Euler
combinations on the source basis vectors and their images. -/
theorem finiteSlice_z_intertwining
    {A H V K L J : Type*} [Ring A] [Algebra ℂ A]
    [AddCommGroup H] [Module ℂ H] [AddCommGroup V] [Module ℂ V]
    [Fintype K] [Fintype L] [Fintype J]
    (b : Module.Basis K ℂ H) (v : L → V) (ψ : L → K → A)
    (B : J → H ⊗[ℂ] A → H ⊗[ℂ] A) (C : J → V ⊗[ℂ] A → V ⊗[ℂ] A)
    (D : H ⊗[ℂ] A → H ⊗[ℂ] A) (E : V ⊗[ℂ] A → V ⊗[ℂ] A)
    (w : J → A) (a : K → A) (δ : A → A)
    (T : H ⊗[ℂ] A →+ H ⊗[ℂ] A) (U : V ⊗[ℂ] A →+ V ⊗[ℂ] A) :
    let e := TensorProduct.comm ℂ H A
    let f := TensorProduct.comm ℂ V A
    let S (s : K → A) := ∑ k, b k ⊗ₜ[ℂ] s k
    let F (s : K → A) := ∑ i, v i ⊗ₜ[ℂ] ∑ k, s k * ψ i k
    let M (x : A) := LinearMap.lTensor H (LinearMap.mulLeft ℂ x)
    let N (x : A) := LinearMap.lTensor V (LinearMap.mulLeft ℂ x)
    (∀ j s t, B j (S s) = S t → C j (F s) = F t) →
    (∀ s t, D (S s) = S t → E (F s) = F t) →
    (∀ c x, e (T (e.symm (c • e x))) = δ c • e x + c • e (T x)) →
    (∀ c y, f (U (f.symm (c • f y))) = δ c • f y + c • f (U y)) →
    (∀ k, let x := b k ⊗ₜ[ℂ] (1 : A)
          T x = M (a k) x - D x - ∑ j, M (w j) (B j x)) →
    (∀ k, let y := ∑ i, v i ⊗ₜ[ℂ] ψ i k
          U y = N (a k) y - E y - ∑ j, N (w j) (C j y)) →
    ∀ s t, T (S s) = S t → U (F s) = F t := by
  classical
  intro e f S F M N hB hD hT hU hX hY
  refine finiteSlice_intertwining_of_columns b v ψ δ id T U hT hU ?_
  intro k
  let s : K → A := Pi.single k 1
  have hs : S s = b k ⊗ₜ[ℂ] (1 : A) := by
    simp [S, s, Pi.single_apply, apply_ite]
  have hf : F s = ∑ i, v i ⊗ₜ[ℂ] ψ i k := by
    simp [F, s, Pi.single_apply, ite_mul]
  obtain ⟨t, ht, hu⟩ := finiteSlice_z_columns b v ψ B C D E w (a k) hB hD s
  change M (a k) (S s) - D (S s) - ∑ j, M (w j) (B j (S s)) = S t at ht
  change N (a k) (F s) - E (F s) - ∑ j, N (w j) (C j (F s)) = F t at hu
  rw [hs] at ht
  rw [hf] at hu
  exact ⟨t, (hX k).trans ht, (hY k).trans hu⟩

end HodgeAtoms
