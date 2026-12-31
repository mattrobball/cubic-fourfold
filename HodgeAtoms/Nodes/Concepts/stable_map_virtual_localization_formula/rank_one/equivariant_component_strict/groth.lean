module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public section
open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

theorem grothMapFullyFaithful {B : Type 1} [Category.{0} B]
    {P Q : LocallyDiscrete B ⥤ᵖ Cat.{0,1}} (a : P ⟶ Q)
    (ha : ∀ b, (a.app b).toFunctor.Full ∧ (a.app b).toFunctor.Faithful) :
    (Pseudofunctor.Grothendieck.map a).Full ∧ (Pseudofunctor.Grothendieck.map a).Faithful := by
  constructor
  · refine ⟨fun {A B} ψ => ?_⟩
    obtain ⟨f₀, hf₀⟩ := (ha ⟨B.base⟩).1.map_surjective
      ((a.naturality ψ.base.toLoc).hom.toNatTrans.app A.fiber ≫ ψ.fiber)
    refine ⟨⟨ψ.base, f₀⟩, Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_⟩
    change eqToHom rfl ≫ ((Pseudofunctor.Grothendieck.map a).map ⟨ψ.base, f₀⟩).fiber = ψ.fiber
    rw [eqToHom_refl, Category.id_comp]
    change (a.naturality ψ.base.toLoc).inv.toNatTrans.app A.fiber ≫
      (a.app ⟨B.base⟩).toFunctor.map f₀ = ψ.fiber
    rw [hf₀]
    have hinv : (a.naturality ψ.base.toLoc).inv.toNatTrans.app A.fiber ≫
        (a.naturality ψ.base.toLoc).hom.toNatTrans.app A.fiber = 𝟙 _ :=
      congrArg (fun τ => τ.toNatTrans.app A.fiber) (a.naturality ψ.base.toLoc).inv_hom_id
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ ψ.fiber) hinv).trans (Category.id_comp _))
  · refine ⟨fun {A B} {φ₁ φ₂} h => ?_⟩
    obtain ⟨b₁, f₁⟩ := φ₁
    obtain ⟨b₂, f₂⟩ := φ₂
    have hb : b₁ = b₂ := congrArg (fun k => k.base) h
    subst hb
    have hfib := Pseudofunctor.Grothendieck.Hom.congr h
    change (a.naturality b₁.toLoc).inv.toNatTrans.app A.fiber ≫
        (a.app ⟨B.base⟩).toFunctor.map f₁ =
      eqToHom rfl ≫ ((a.naturality b₁.toLoc).inv.toNatTrans.app A.fiber ≫
        (a.app ⟨B.base⟩).toFunctor.map f₂) at hfib
    rw [eqToHom_refl, Category.id_comp] at hfib
    have hIso : IsIso ((a.naturality b₁.toLoc).inv.toNatTrans.app A.fiber) :=
      ⟨(a.naturality b₁.toLoc).hom.toNatTrans.app A.fiber,
        by simp [← Cat.Hom₂.comp_app], by simp [← Cat.Hom₂.comp_app]⟩
    have hf : f₁ = f₂ := (ha ⟨B.base⟩).2.map_injective ((cancel_epi _).mp hfib)
    subst hf
    rfl

end HodgeAtoms
