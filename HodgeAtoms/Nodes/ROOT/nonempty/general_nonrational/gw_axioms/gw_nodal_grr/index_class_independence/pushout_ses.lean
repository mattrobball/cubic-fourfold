module

public import Mathlib.Algebra.Homology.ShortComplex.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Abelian.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Given two short exact sequences `0 ⟶ V ⟶ A₀ ⟶ B₀ ⟶ 0` and `0 ⟶ V ⟶ A₁ ⟶ B₁ ⟶ 0`
in an abelian category, the pushout `pushout a₀ a₁` sits in short exact sequences
`0 ⟶ A₀ ⟶ pushout a₀ a₁ ⟶ B₁ ⟶ 0` and `0 ⟶ A₁ ⟶ pushout a₀ a₁ ⟶ B₀ ⟶ 0`. -/
theorem pushout_shortExact_pair {A : Type*} [Category A] [Abelian A] {V A₀ A₁ B₀ B₁ : A}
    (a₀ : V ⟶ A₀) (b₀ : A₀ ⟶ B₀) (a₁ : V ⟶ A₁) (b₁ : A₁ ⟶ B₁)
    (w₀ : a₀ ≫ b₀ = 0) (w₁ : a₁ ≫ b₁ = 0)
    (h₀ : (ShortComplex.mk a₀ b₀ w₀).ShortExact)
    (h₁ : (ShortComplex.mk a₁ b₁ w₁).ShortExact) :
    ∃ (g₀ : pushout a₀ a₁ ⟶ B₁) (g₁ : pushout a₀ a₁ ⟶ B₀)
      (z₀ : pushout.inl a₀ a₁ ≫ g₀ = 0) (z₁ : pushout.inr a₀ a₁ ≫ g₁ = 0),
      (ShortComplex.mk _ g₀ z₀).ShortExact ∧ (ShortComplex.mk _ g₁ z₁).ShortExact := by
  have : Mono a₀ := h₀.mono_f
  have : Mono a₁ := h₁.mono_f
  have : Epi b₀ := h₀.epi_g
  have : Epi b₁ := h₁.epi_g
  let g₀ : pushout a₀ a₁ ⟶ B₁ := pushout.desc 0 b₁ (by simp [w₁])
  let g₁ : pushout a₀ a₁ ⟶ B₀ := pushout.desc b₀ 0 (by simp [w₀])
  have z₀ : pushout.inl a₀ a₁ ≫ g₀ = 0 := pushout.inl_desc 0 b₁ (by simp [w₁])
  have z₁ : pushout.inr a₀ a₁ ≫ g₁ = 0 := pushout.inr_desc b₀ 0 (by simp [w₀])
  have hrg₀ : pushout.inr a₀ a₁ ≫ g₀ = b₁ := pushout.inr_desc 0 b₁ (by simp [w₁])
  have hlg₁ : pushout.inl a₀ a₁ ≫ g₁ = b₀ := pushout.inl_desc b₀ 0 (by simp [w₀])
  have : Mono (pushout.inl a₀ a₁) :=
    Abelian.mono_inl_of_isColimit
      (s := PushoutCocone.mk (pushout.inl a₀ a₁) (pushout.inr a₀ a₁) pushout.condition)
      a₀ a₁ (pushoutIsPushout a₀ a₁)
  have : Mono (pushout.inr a₀ a₁) :=
    Abelian.mono_inr_of_isColimit
      (s := PushoutCocone.mk (pushout.inl a₀ a₁) (pushout.inr a₀ a₁) pushout.condition)
      a₀ a₁ (pushoutIsPushout a₀ a₁)
  have : Epi g₀ := epi_of_epi_fac hrg₀
  have : Epi g₁ := epi_of_epi_fac hlg₁
  have hcok₀ : IsColimit (CokernelCofork.ofπ g₀ z₀) :=
    CokernelCofork.IsColimit.ofπ' g₀ z₀ fun {W} k hk => by
      have hcomp : a₁ ≫ pushout.inr a₀ a₁ ≫ k = 0 := by
        rw [← Category.assoc, ← pushout.condition, Category.assoc, hk, comp_zero]
      obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' h₁.gIsCokernel (pushout.inr a₀ a₁ ≫ k) hcomp
      refine ⟨l, pushout.hom_ext ?_ ?_⟩
      · rw [← Category.assoc, z₀, zero_comp, hk]
      · rw [← Category.assoc, hrg₀]
        exact hl
  have hcok₁ : IsColimit (CokernelCofork.ofπ g₁ z₁) :=
    CokernelCofork.IsColimit.ofπ' g₁ z₁ fun {W} k hk => by
      have hcomp : a₀ ≫ pushout.inl a₀ a₁ ≫ k = 0 := by
        rw [← Category.assoc, pushout.condition, Category.assoc, hk, comp_zero]
      obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' h₀.gIsCokernel (pushout.inl a₀ a₁ ≫ k) hcomp
      refine ⟨l, pushout.hom_ext ?_ ?_⟩
      · rw [← Category.assoc, hlg₁]
        exact hl
      · rw [← Category.assoc, z₁, zero_comp, hk]
  refine ⟨g₀, g₁, z₀, z₁, ?_, ?_⟩
  · exact
      { exact := ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ g₀ z₀) hcok₀
        mono_f := inferInstance
        epi_g := inferInstance }
  · exact
      { exact := ShortComplex.exact_of_g_is_cokernel (ShortComplex.mk _ g₁ z₁) hcok₁
        mono_f := inferInstance
        epi_g := inferInstance }

end HodgeAtoms.Stack
