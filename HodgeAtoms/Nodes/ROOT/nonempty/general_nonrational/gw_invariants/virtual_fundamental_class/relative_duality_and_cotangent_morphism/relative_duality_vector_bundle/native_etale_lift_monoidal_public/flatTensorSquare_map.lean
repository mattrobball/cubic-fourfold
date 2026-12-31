module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Category

public section
open CategoryTheory MonoidalCategory
namespace HodgeAtoms

/-- Push a cochain square through a functor, using naturality of a comparison
with the tensor of the images at just the given pair. -/
theorem flatTensorSquare_map {A D : Type*} [Category* A] [Category* D] [MonoidalCategory D]
    (Q : A ⥤ D) {x y x' y' z u v a b c : A}
    (f : x ⟶ x') (g : y ⟶ y') (t : z ⟶ u)
    (s : Q.obj x ⊗ Q.obj y ⟶ Q.obj z) (s' : Q.obj x' ⊗ Q.obj y' ⟶ Q.obj u)
    (i : z ⟶ a) (j : a ⟶ b) (k : b ⟶ c) (l : c ⟶ v) (p : u ⟶ v)
    (hn : (Q.map f ⊗ₘ Q.map g) ≫ s' = s ≫ Q.map t)
    (h : i ≫ j ≫ k ≫ l = t ≫ p) :
    (s ≫ Q.map i) ≫ Q.map j ≫ Q.map k ≫ Q.map l =
      (Q.map f ⊗ₘ Q.map g) ≫ s' ≫ Q.map p := by
  rw [Category.assoc, ← Category.assoc (Q.map f ⊗ₘ Q.map g), hn, Category.assoc,
    ← Q.map_comp, ← Q.map_comp, ← Q.map_comp, h, Q.map_comp]
end HodgeAtoms
