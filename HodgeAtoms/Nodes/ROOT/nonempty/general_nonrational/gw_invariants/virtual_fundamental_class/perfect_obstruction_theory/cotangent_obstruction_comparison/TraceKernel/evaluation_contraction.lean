module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import StacksFrontier.CategoryTheory.Monoidal.ConjugateMonoidal

public section
namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal

/-- Evaluation with a coefficient commutes with transport through two monoidal functors. -/
theorem traceKernel_evaluation_contraction
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (F : C ⥤ D) (L : D ⥤ E) (G : C ⥤ E) [F.Monoidal] [L.Monoidal] [G.Monoidal]
    (σ : F ⋙ L ⟶ G) [NatTrans.IsMonoidal σ]
    {X W : C} {N : D} {A B : E} (ev : X ⊗ W ⟶ 𝟙_ C)
    (a : A ⟶ L.obj (F.obj X)) (b : L.obj N ⟶ B) :
    let e := μ F X W ≫ F.map ev ≫ η F
    let t := (α_ (F.obj X) (F.obj W) N).inv ≫ e ▷ N ≫ (λ_ N).hom
    let v := μ G X W ≫ G.map ev ≫ η G
    let c := δ L (F.obj W) N ≫ (σ.app W ⊗ₘ b)
    a ▷ L.obj (F.obj W ⊗ N) ≫ μ L (F.obj X) (F.obj W ⊗ N) ≫ L.map t ≫ b =
      ((a ≫ σ.app X) ⊗ₘ c) ≫ (α_ (G.obj X) (G.obj W) B).inv ≫ v ▷ B ≫ (λ_ B).hom := by
  intro e t v c
  have hu : σ.app (𝟙_ C) ≫ η G = η (F ⋙ L) := by
    apply (cancel_epi (ε (F ⋙ L))).mp
    rw [NatTrans.IsMonoidal.unit_assoc, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  have he : L.map e ≫ η L = δ L (F.obj X) (F.obj W) ≫ (σ.app X ⊗ₘ σ.app W) ≫ v := by
    apply (cancel_epi (μ L (F.obj X) (F.obj W))).mp
    dsimp only [e, v]
    rw [Functor.Monoidal.μ_δ_assoc, ← NatTrans.IsMonoidal.tensor_assoc,
      ← σ.naturality_assoc, hu]
    simp only [Functor.map_comp, Functor.comp_map, comp_μ, comp_η, Category.assoc]
  dsimp only [t, c]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.OplaxMonoidal.left_unitality_hom, Category.assoc,
    ← δ_natural_left_assoc, Category.assoc (η L ▷ _), ← comp_whiskerRight_assoc, he, comp_whiskerRight,
    comp_whiskerRight, Category.assoc, Category.assoc,
    ← Functor.OplaxMonoidal.associativity_inv_assoc, Functor.Monoidal.μ_δ_assoc]
  rw [← leftUnitor_naturality, ← tensorHom_id v, ← id_tensorHom _ b,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp,
    ← tensorHom_id (σ.app X ⊗ₘ σ.app W), tensorHom_comp_tensorHom_assoc,
    Category.id_comp]
  have aux : (((σ.app X ⊗ₘ σ.app W) ≫ v) ⊗ₘ b) =
      ((σ.app X ⊗ₘ σ.app W) ⊗ₘ b) ≫ v ▷ B := by
    rw [← tensorHom_id v, tensorHom_comp_tensorHom, Category.comp_id]
  rw [aux, Category.assoc, ← associator_inv_naturality_assoc,
    ← tensorHom_id a, ← id_tensorHom _ (δ L _ _), tensorHom_comp_tensorHom_assoc,
    Category.comp_id, Category.id_comp, tensorHom_comp_tensorHom_assoc]

end HodgeAtoms.Stack
