module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LocallyBijective

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v

/-- On a small site: a type-valued presheaf which separates at every object and glues at the
terminal object `T` (for every covering sieve of `T`) has a bijective sheafification map at `T`. -/
@[blueprint "HodgeAtoms.Stack.toSheafify_bijective_terminal"]
theorem toSheafify_bijective_terminal
    {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
    {T : C} [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]
    (P : Cᵒᵖ ⥤ Ab.{v})
    (hsep : ∀ (W : C) (S : Sieve W), S ∈ J W → ∀ x y : P.obj (op W),
      (∀ (W' : C) (g : W' ⟶ W), S g → P.map g.op x = P.map g.op y) → x = y)
    (hglue : ∀ (S : Sieve T), S ∈ J T →
      ∀ (fam : ∀ (W' : C) (g : W' ⟶ T), S g → P.obj (op W')),
      (∀ (W₁ W₂ Z : C) (g₁ : W₁ ⟶ T) (g₂ : W₂ ⟶ T) (h₁ : S g₁) (h₂ : S g₂)
        (k₁ : Z ⟶ W₁) (k₂ : Z ⟶ W₂), k₁ ≫ g₁ = k₂ ≫ g₂ →
        P.map k₁.op (fam W₁ g₁ h₁) = P.map k₂.op (fam W₂ g₂ h₂)) →
      ∃ x : P.obj (op T), ∀ (W' : C) (g : W' ⟶ T) (hg : S g), P.map g.op x = fam W' g hg) :
    Function.Bijective ((CategoryTheory.toSheafify J P).app (op T)) := by
  let P' : Cᵒᵖ ⥤ Type v := P ⋙ forget Ab.{v}
  let Q' : Cᵒᵖ ⥤ Type v := CategoryTheory.sheafify J P ⋙ forget Ab.{v}
  let η : P' ⟶ Q' := CategoryTheory.Functor.whiskerRight (CategoryTheory.toSheafify J P) (forget Ab.{v})
  have hQ : Presieve.IsSheaf J Q' :=
    (CategoryTheory.isSheaf_iff_isSheaf_of_type J _).1
      ((CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget J
        (CategoryTheory.sheafify J P) (forget Ab.{v})).1
        ((CategoryTheory.presheafToSheaf _ _).obj P).property)
  have hinj : ∀ (W : C), Function.Injective (η.app (op W)) := by
    intro W x y hxy
    have hS := (inferInstance : Presheaf.IsLocallyInjective J η).equalizerSieve_mem x y hxy
    exact hsep W _ hS x y fun W' g hg => hg
  refine ⟨hinj T, fun q => ?_⟩
  have hS := (inferInstance : Presheaf.IsLocallySurjective J η).imageSieve_mem q
  let fam : ∀ (W' : C) (g : W' ⟶ T), (Presheaf.imageSieve η q) g → P'.obj (op W') :=
    fun _ _ hg => hg.choose
  have hfam_spec : ∀ (W' : C) (g : W' ⟶ T) (hg : (Presheaf.imageSieve η q) g),
      η.app (op W') (fam W' g hg) = Q'.map g.op q := fun _ _ hg => hg.choose_spec
  have hcompat : ∀ (W₁ W₂ Z : C) (g₁ : W₁ ⟶ T) (g₂ : W₂ ⟶ T)
      (h₁ : (Presheaf.imageSieve η q) g₁) (h₂ : (Presheaf.imageSieve η q) g₂)
      (k₁ : Z ⟶ W₁) (k₂ : Z ⟶ W₂), k₁ ≫ g₁ = k₂ ≫ g₂ →
      P'.map k₁.op (fam W₁ g₁ h₁) = P'.map k₂.op (fam W₂ g₂ h₂) := by
    intro W₁ W₂ Z g₁ g₂ h₁ h₂ k₁ k₂ hk
    apply hinj Z
    have hn₁ := NatTrans.naturality_apply η k₁.op (fam W₁ g₁ h₁)
    have hn₂ := NatTrans.naturality_apply η k₂.op (fam W₂ g₂ h₂)
    rw [hn₁, hn₂, hfam_spec W₁ g₁ h₁, hfam_spec W₂ g₂ h₂]
    change (Q'.map g₁.op ≫ Q'.map k₁.op) q = (Q'.map g₂.op ≫ Q'.map k₂.op) q
    rw [← Q'.map_comp, ← Q'.map_comp, ← op_comp, ← op_comp, hk]
  obtain ⟨x, hx⟩ := hglue _ hS fam hcompat
  refine ⟨x, ?_⟩
  refine (hQ _ hS).isSeparatedFor.ext fun Y f hf => ?_
  rw [show ((CategoryTheory.toSheafify J P).app (op T)) x = η.app (op T) x from rfl,
    ← NatTrans.naturality_apply η f.op x,
    show (P'.map f.op) x = (P.map f.op) x from rfl, hx Y f hf]
  exact hf.choose_spec

end HodgeAtoms.Stack
