module
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- Assemble the component triangles on the finite sums, retaining the
diagonal second morphism. -/
theorem bigJFixed_weight_sum_triangle {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [HasFiniteBiproducts C] {n : ℕ} {A B D : Fin n → C}
    (t : ∀ i, B i ⟶ D i)
    (h : ∀ i, ∃ (a : A i ⟶ B i) (δ : D i ⟶ (A i)⟦(1 : ℤ)⟧),
      Triangle.mk a (t i) δ ∈ distTriang C) :
    ∃ (j : ⨁ A ⟶ ⨁ B) (v : ⨁ D ⟶ (⨁ A)⟦(1 : ℤ)⟧),
      Triangle.mk j (biproduct.map t) v ∈ distTriang C := by
  choose a δ ha using h
  let T := fun i => Triangle.mk (a i) (t i) (δ i)
  have ht := productTriangle_distinguished T ha
  have sq {X Y : Fin n → C} (u : ∀ i, X i ⟶ Y i) :
      biproduct.map u ≫ (biproduct.isoProduct Y).hom =
        (biproduct.isoProduct X).hom ≫ Limits.Pi.map u := by
    apply Pi.hom_ext
    intro i
    simp
  refine ⟨biproduct.map a, (biproduct.isoProduct D).hom ≫ (productTriangle T).mor₃ ≫
    (biproduct.isoProduct A).inv⟦(1 : ℤ)⟧', isomorphic_distinguished _ ht _
      (Triangle.isoMk _ _ (biproduct.isoProduct A) (biproduct.isoProduct B)
        (biproduct.isoProduct D) (sq a) (sq t) ?_)⟩
  simp only [Triangle.mk_mor₃, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
  rw [(shiftFunctor C (1 : ℤ)).map_id,Category.comp_id]
end HodgeAtoms.Stack
