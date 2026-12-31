module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Category
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action

public section
open CategoryTheory MonoidalCategory
namespace HodgeAtoms

/-- Multiplicativity of the scalars on a jointly monic family implies
the cocycle equation for an action transported along three faces. -/
theorem scalar_action_cocycle {C D : Type*} [Category* C] [Category* D] [MonoidalCategory D]
    {I : Type*} {X : C} (e : I → (X ⟶ X)) (α : X ⟶ X)
    (R M B : C ⥤ D) (m : R.obj X ≅ M.obj X) (b : R.obj X ≅ B.obj X)
    (hm : ∀ i, m.hom ≫ M.map (e i) = R.map (e i) ≫ m.hom)
    (hb : ∀ i, b.hom ≫ B.map (e i) = R.map (e i) ≫ b.hom)
    (hext : ∀ f g : R.obj X ⟶ R.obj X, (∀ i, f ≫ R.map (e i) = g ≫ R.map (e i)) → f = g)
    (s t : I → (𝟙_ D ⟶ 𝟙_ D))
    (hr : ∀ i, R.map α ≫ R.map (e i) = R.map (e i) ≫
      (λ_ (R.obj X)).inv ≫ (s i ▷ R.obj X) ≫ (λ_ (R.obj X)).hom)
    (hB : ∀ i, B.map α ≫ B.map (e i) = B.map (e i) ≫
      (λ_ (B.obj X)).inv ≫ (t i ▷ B.obj X) ≫ (λ_ (B.obj X)).hom)
    (hM : ∀ i, M.map α ≫ M.map (e i) = M.map (e i) ≫
      (λ_ (M.obj X)).inv ≫ ((s i ≫ t i) ▷ M.obj X) ≫ (λ_ (M.obj X)).hom) :
    m.hom ≫ M.map α ≫ m.inv = R.map α ≫ b.hom ≫ B.map α ≫ b.inv := by
  let z (a : 𝟙_ D ⟶ 𝟙_ D) (Y : D) := (λ_ Y).inv ≫ (a ▷ Y) ≫ (λ_ Y).hom
  have aux (F : C ⥤ D) (v : R.obj X ≅ F.obj X) (i : I) (a : 𝟙_ D ⟶ 𝟙_ D)
      (hv : v.hom ≫ F.map (e i) = R.map (e i) ≫ v.hom)
      (h : F.map α ≫ F.map (e i) = F.map (e i) ≫ z a (F.obj X)) :
      (v.hom ≫ F.map α ≫ v.inv) ≫ R.map (e i) = R.map (e i) ≫ z a (R.obj X) := by
    have hn : v.inv ≫ R.map (e i) = F.map (e i) ≫ v.inv := by
      rw [v.inv_comp_eq, ← Category.assoc, hv, Category.assoc, v.hom_inv_id, Category.comp_id]
    have hz : z a (F.obj X) ≫ v.inv = v.inv ≫ z a (R.obj X) := unit_action_naturality a v.inv
    rw [Category.assoc, Category.assoc, hn, ← Category.assoc (F.map α), h,
      Category.assoc, hz, ← Category.assoc, hv, Category.assoc, v.hom_inv_id_assoc]
  refine hext _ _ fun i => ?_
  rw [aux M m i _ (hm i) (hM i), Category.assoc (R.map α), aux B b i _ (hb i) (hB i),
    ← Category.assoc (R.map α), hr]
  simp only [z, MonoidalCategory.comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

end HodgeAtoms
