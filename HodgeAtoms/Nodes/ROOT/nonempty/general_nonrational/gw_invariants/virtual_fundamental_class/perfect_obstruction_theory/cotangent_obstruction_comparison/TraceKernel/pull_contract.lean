module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import StacksFrontier.CategoryTheory.Monoidal.ConjugateMonoidal

public section
namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal

/-- Pull a contracted coevaluation through a tensor comparison. The second
factor is compared only after applying the given coefficient map. -/
@[blueprint "HodgeAtoms.Stack.traceKernel_pull_contract"]
theorem traceKernel_pull_contract
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (F : C ⥤ D) (L : D ⥤ E) (G : C ⥤ E) [F.Monoidal] [L.Monoidal] [G.Monoidal]
    (σ : G ⟶ F ⋙ L) [NatTrans.IsMonoidal σ]
    {X Y : C} {V A N Z : D} {V₁ N₁ Z₁ : E}
    [ExactPairing X Y] [ExactPairing V A]
    (p : F.obj X ⟶ V) (q : F.obj Y ⟶ A) (b : A ⟶ N) (c : V ⊗ N ⟶ Z)
    (m : L.obj V ⟶ V₁) (n : L.obj N ⟶ N₁) (w : L.obj Z ⟶ Z₁)
    (p₁ : G.obj X ⟶ V₁) (q₁ : G.obj Y ⟶ N₁) (c₁ : V₁ ⊗ N₁ ⟶ Z₁)
    (h : η_ V A = ε F ≫ F.map (η_ X Y) ≫ δ F X Y ≫ (p ⊗ₘ q))
    (hc : L.map c ≫ w = δ L V N ≫ (m ⊗ₘ n) ≫ c₁)
    (hp : σ.app X ≫ L.map p ≫ m = p₁)
    (hq : σ.app Y ≫ L.map q ≫ L.map b ≫ n = q₁) :
    ε L ≫ L.map (η_ V A ≫ V ◁ b ≫ c) ≫ w =
      ε G ≫ G.map (η_ X Y) ≫ δ G X Y ≫ (p₁ ⊗ₘ q₁) ≫ c₁ := by
  rw [h, ← id_tensorHom V b]
  simp only [Functor.map_comp, Category.assoc]
  rw [hc, ← δ_natural_assoc, ← δ_natural_assoc, ← Category.assoc (ε L), ← comp_ε,
    ← Category.assoc (L.map (δ F X Y)), ← comp_δ]
  change ε (F ⋙ L) ≫ (F ⋙ L).map (η_ X Y) ≫ δ (F ⋙ L) X Y ≫
    (L.map p ⊗ₘ L.map q) ≫ (L.map (𝟙 V) ⊗ₘ L.map b) ≫ (m ⊗ₘ n) ≫ c₁ = _
  rw [← NatTrans.IsMonoidal.unit (τ := σ), Category.assoc,
    ← σ.naturality_assoc, Stacks.CategoryTheory.NatTrans.IsMonoidal.app_tensor_comp_δ_assoc]
  simp only [tensorHom_comp_tensorHom_assoc, Functor.map_id, Category.id_comp,
    hp, hq]

end HodgeAtoms.Stack
