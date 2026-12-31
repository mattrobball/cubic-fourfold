module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import StacksFrontier.CategoryTheory.Monoidal.ConjugateMonoidal

public section
namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal

/-- Coevaluations transported from the same pairing agree along a monoidal
comparison of the two pullback paths. -/
@[blueprint "HodgeAtoms.Stack.dmTraceKernel_coevaluation_transport"]
theorem dmTraceKernel_coevaluation_transport
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (F : C ⥤ D) (L : D ⥤ E) (G : C ⥤ E) [F.Monoidal] [L.Monoidal] [G.Monoidal]
    (σ : F ⋙ L ⟶ G) [NatTrans.IsMonoidal σ]
    {X Y : C} {V A : D} {V₁ A₁ : E}
    [ExactPairing X Y] [ExactPairing V A] [ExactPairing V₁ A₁]
    (p : F.obj X ⟶ V) (q : F.obj Y ⟶ A) (p₁ : G.obj X ⟶ V₁) (q₁ : G.obj Y ⟶ A₁)
    (m : L.obj V ⟶ V₁) (d : L.obj A ⟶ A₁)
    (hp : L.map p ≫ m = σ.app X ≫ p₁) (hq : L.map q ≫ d = σ.app Y ≫ q₁)
    (h : η_ V A = ε F ≫ F.map (η_ X Y) ≫ δ F X Y ≫ (p ⊗ₘ q))
    (h₁ : η_ V₁ A₁ = ε G ≫ G.map (η_ X Y) ≫ δ G X Y ≫ (p₁ ⊗ₘ q₁)) :
    η_ V₁ A₁ = ε L ≫ L.map (η_ V A) ≫ δ L V A ≫ (m ⊗ₘ d) := by
  rw [h₁, h, ← NatTrans.IsMonoidal.unit (τ := σ), Category.assoc, ← σ.naturality_assoc,
    Stacks.CategoryTheory.NatTrans.IsMonoidal.app_tensor_comp_δ_assoc,
    comp_ε, comp_δ]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
  rw [← δ_natural_assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hp, hq]

end HodgeAtoms.Stack
