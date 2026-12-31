module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_comp

public section

open CategoryTheory AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Five squares of stacks that commute up to isomorphism, four of them around a map `i` that is
fully faithful on every fibre, give the fifth square: if `f₀` and `f` commute with `i'` and `i`, if `q`
covers `p`, if `s` covers `t`, if `p`, `f`, `r`, `t` commute, and if `j`, `r`, `r₀`, `l` commute, then
`q ≫ f₀` and `r₀ ≫ s` are isomorphic. -/
theorem nonempty_iso_of_prism
    {A B P Q C C' D D' : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {q : A ⟶ C'} {f₀ : C' ⟶ C} {i' : C' ⟶ D'} {i : C ⟶ D} {f : D' ⟶ D}
    {j : A ⟶ P} {p : P ⟶ D'} {r : P ⟶ Q} {t : Q ⟶ D}
    {r₀ : A ⟶ B} {l : B ⟶ Q} {s : B ⟶ C}
    (hi : ∀ S : LocallyDiscrete Scheme.{u}ᵒᵖ, (i.app S).toFunctor.FullyFaithful)
    (h₁ : Nonempty (f₀ ≫ i ≅ i' ≫ f)) (h₂ : Nonempty (q ≫ i' ≅ j ≫ p))
    (h₃ : Nonempty (r ≫ t ≅ p ≫ f)) (h₄ : Nonempty (j ≫ r ≅ r₀ ≫ l))
    (h₅ : Nonempty (s ≫ i ≅ l ≫ t)) :
    Nonempty (q ≫ f₀ ≅ r₀ ≫ s) := by
  obtain ⟨c₁⟩ := h₁
  obtain ⟨c₂⟩ := h₂
  obtain ⟨c₃⟩ := h₃
  obtain ⟨c₄⟩ := h₄
  obtain ⟨c₅⟩ := h₅
  exact cancel_fullyFaithful_iso _ _ i hi
    (α_ q f₀ i ≪≫ Bicategory.whiskerLeftIso q c₁ ≪≫ (α_ q i' f).symm ≪≫
      Bicategory.whiskerRightIso c₂ f ≪≫ α_ j p f ≪≫ Bicategory.whiskerLeftIso j c₃.symm ≪≫
      (α_ j r t).symm ≪≫ Bicategory.whiskerRightIso c₄ t ≪≫ α_ r₀ l t ≪≫
      Bicategory.whiskerLeftIso r₀ c₅.symm ≪≫ (α_ r₀ s i).symm)

end HodgeAtoms.Stack
