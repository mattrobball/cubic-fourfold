module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree
import all HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopStageDegree

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
  (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
  (H : Type) [AddCommGroup H] [Module ℂ H]
  (V : ℕ → Type) [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]







theorem loopStageDegree_eq_span (n : ℕ) (w : ℤ) :
    loopStageDegree degΓ ω degx pos V n w =
      Submodule.span ℂ {t | ∃ (i : ℕ) (φ : ⨁ i, V i) (f : LaurentSeries (Stage ω degx pos n)),
        φ ∈ DirectSum.summand ℂ V i ∧
          (∀ k : ℤ, f.coeff k ∈ TauCeti.GradedAlgebra.quotientPiece
            (polyGrading degΓ degx).piece (filtration ω degx pos n) (w - (i : ℤ) - 2 * k)) ∧
          t = f ⊗ₜ[ℂ] φ} := by
  apply le_antisymm
  · intro t ht
    have key : ∀ s ∈ gradedTensorDegreePiece (V := V) (laurentDegree degΓ ω degx pos n) w,
        (TensorProduct.comm ℂ (LaurentSeries (Stage ω degx pos n)) (⨁ i, V i)).symm s ∈
          Submodule.span ℂ {t | ∃ (i : ℕ) (φ : ⨁ i, V i)
            (f : LaurentSeries (Stage ω degx pos n)), φ ∈ DirectSum.summand ℂ V i ∧
              (∀ k : ℤ, f.coeff k ∈ TauCeti.GradedAlgebra.quotientPiece
                (polyGrading degΓ degx).piece (filtration ω degx pos n)
                  (w - (i : ℤ) - 2 * k)) ∧ t = f ⊗ₜ[ℂ] φ} := by
      intro s hs
      rw [gradedTensorDegreePiece] at hs
      induction hs using Submodule.iSup_induction' with
      | mem i s hs =>
        obtain ⟨r, rfl⟩ := hs
        induction r using TensorProduct.induction_on with
        | zero => rw [map_zero, map_zero]; exact Submodule.zero_mem _
        | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy
        | tmul v f =>
          exact Submodule.subset_span ⟨i, DirectSum.lof ℂ ℕ V i v, f,
            DirectSum.lof_mem_summand i v, f.2, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    have h := key _ ht
    rwa [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
  · rw [Submodule.span_le]
    rintro t ⟨i, φ, f, hφ, hf, rfl⟩
    rw [DirectSum.summand_def] at hφ
    obtain ⟨v, rfl⟩ := hφ
    exact Submodule.mem_iSup_of_mem (p := fun i : ℕ => LinearMap.range (TensorProduct.map
      (DirectSum.lof ℂ ℕ V i) (laurentDegree degΓ ω degx pos n (w - i)).subtype)) i
      ⟨v ⊗ₜ[ℂ] ⟨f, hf⟩, rfl⟩
















end HodgeAtoms.QRR
