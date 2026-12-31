module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod

/-!
# Pullbacks of an equivariant morphism along translated morphisms

Let a monoid object `G` act on `X` and `Y` and let `π : X ⟶ Y` be equivariant. Translating a
morphism `a : V ⟶ Y` by an invertible morphism `u : V ⟶ G` does not change the pullback of `π`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

/-- If `P` is the pullback of an equivariant morphism `π : X ⟶ Y` along `a : V ⟶ Y`, and
`u : V ⟶ G` is invertible with inverse `u'`, then `P` is also the pullback of `π` along the
translate `u • a`, with the second projection translated by `u`. -/
theorem isPullback_smul {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {G X Y V P : C} [MonObj G] [ModObj G X] [ModObj G Y]
    {p : P ⟶ V} {q : P ⟶ X} {a : V ⟶ Y} {π : X ⟶ Y} [IsModHom G π]
    (h : IsPullback p q a π) (u u' : V ⟶ G) (hu : u' * u = 1) (hu' : u * u' = 1) :
    IsPullback p ((p ≫ u) • q) (u • a) π := by
  have h1 : ∀ {Z W : C} (g : Z ⟶ V) (x : Z ⟶ W) [ModObj G W], (g ≫ u') • (g ≫ u) • x = x := by
    intro Z W g x _
    rw [smul_smul, ← MonObj.comp_mul, hu, MonObj.comp_one, one_smul]
  have h2 : ∀ {Z W : C} (g : Z ⟶ V) (x : Z ⟶ W) [ModObj G W], (g ≫ u) • (g ≫ u') • x = x := by
    intro Z W g x _
    rw [smul_smul, ← MonObj.comp_mul, hu', MonObj.comp_one, one_smul]
  have hw : p ≫ (u • a) = ((p ≫ u) • q) ≫ π := by
    rw [ModObj.comp_smul, IsModHom.map_smul, h.w]
  have key : ∀ s : PullbackCone (u • a) π, s.fst ≫ a = ((s.fst ≫ u') • s.snd) ≫ π := by
    intro s
    rw [IsModHom.map_smul, ← s.condition, ModObj.comp_smul, h1]
  refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => h.lift s.fst ((s.fst ≫ u') • s.snd) (key s))
    (fun s => h.lift_fst _ _ _) (fun s => ?_) (fun s m h₁ h₂ => ?_)⟩⟩
  · rw [ModObj.comp_smul, ← Category.assoc, h.lift_fst, h.lift_snd, h2]
  · apply h.hom_ext
    · rw [h.lift_fst, h₁]
    · rw [h.lift_snd, ← h₂, ModObj.comp_smul, ← Category.assoc, h₁, h1]

end HodgeAtoms
