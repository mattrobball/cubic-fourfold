module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import StacksFrontier.CategoryTheory.Monoidal.RigidShortExact

public section
namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal

/-- Compatibility of the kernel formula with change of test. The maps on
coefficients and on the tensor comparison targets need not be invertible. -/
theorem traceKernel_map_curry
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D) [F.Monoidal]
    {V A E B W : C} {V' A' E' B' W' : D}
    [ExactPairing V A] [ExactPairing V' A']
    (k : A ⟶ E) (x : E ⟶ B) (c : V ⊗ B ⟶ W)
    (k' : A' ⟶ E') (x' : E' ⟶ B') (c' : V' ⊗ B' ⟶ W')
    (v : F.obj V ⟶ V') (d : F.obj A ⟶ A') (e : F.obj E ⟶ E')
    (b : F.obj B ⟶ B') (w : F.obj W ⟶ W')
    (hp : η_ V' A' = ε F ≫ F.map (η_ V A) ≫ δ F V A ≫ (v ⊗ₘ d))
    (hk : d ≫ k' = F.map k ≫ e)
    (hx : e ≫ x' = F.map x ≫ b)
    (hc : F.map c ≫ w = δ F V B ≫ (v ⊗ₘ b) ≫ c') :
    tensorLeftHomEquiv (𝟙_ D) V' A' B' ((ρ_ A').hom ≫ k' ≫ x') ≫ c' =
      ε F ≫ F.map (tensorLeftHomEquiv (𝟙_ C) V A B ((ρ_ A).hom ≫ k ≫ x) ≫ c) ≫ w := by
  have h : d ≫ k' ≫ x' = F.map (k ≫ x) ≫ b := by
    rw [← Category.assoc, hk, Category.assoc, hx, Functor.map_comp, Category.assoc]
  rw [Stacks.CategoryTheory.tensorLeftHomEquiv_unit_apply,
    Stacks.CategoryTheory.tensorLeftHomEquiv_unit_apply, hp, Functor.map_comp,
    Functor.map_comp F (η_ V A)]
  simp only [Category.assoc]
  rw [hc, ← δ_natural_right_assoc, tensorHom_comp_whiskerLeft_assoc,
    whiskerLeft_comp_tensorHom_assoc, h]

end HodgeAtoms.Stack
