module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Tensoring with a coproduct of units

If `G` is a coproduct of copies of the tensor unit, then `G ⊗ K` is a coproduct of copies of `K`,
naturally in `K`. So a functor that preserves these coproducts and inverts a map `g` also inverts
`G ◁ g`.
-/

public section

open CategoryTheory Limits MonoidalCategory

namespace HodgeAtoms

/-- A map between coproducts with isomorphisms on the summands is an isomorphism. -/
private theorem isIso_of_cofan_isos {C I : Type*} [Category* C] {X Y : I → C} {P Q : C}
    (p : ∀ i, X i ⟶ P) (hp : IsColimit (Cofan.mk P p)) (q : ∀ i, Y i ⟶ Q)
    (hq : IsColimit (Cofan.mk Q q)) (a : ∀ i, X i ⟶ Y i) [∀ i, IsIso (a i)] (m : P ⟶ Q)
    (hm : ∀ i, p i ≫ m = a i ≫ q i) : IsIso m := by
  have hp' : ∀ (T : C) (k : ∀ i, X i ⟶ T) (i : I),
      p i ≫ Cofan.IsColimit.desc hp k = k i := fun T k i => Cofan.IsColimit.fac hp k i
  have hq' : ∀ (T : C) (k : ∀ i, Y i ⟶ T) (i : I),
      q i ≫ Cofan.IsColimit.desc hq k = k i := fun T k i => Cofan.IsColimit.fac hq k i
  refine ⟨Cofan.IsColimit.desc hq fun i => inv (a i) ≫ p i, ?_, ?_⟩
  · refine Cofan.IsColimit.hom_ext hp _ _ fun i => ?_
    change p i ≫ m ≫ _ = p i ≫ 𝟙 _
    rw [reassoc_of% hm i, hq', IsIso.hom_inv_id_assoc, Category.comp_id]
  · refine Cofan.IsColimit.hom_ext hq _ _ fun i => ?_
    change q i ≫ _ ≫ m = q i ≫ 𝟙 _
    rw [← Category.assoc, hq', Category.assoc, hm, IsIso.inv_hom_id_assoc, Category.comp_id]

/-- Let `G` be a coproduct of copies of the tensor unit, `H` a functor and `g : K ⟶ K'` a map with
`H g` an isomorphism. If tensoring with `K` and `K'` and the functor `H` preserve the coproducts in
question, then `H (G ◁ g)` is an isomorphism. -/
@[blueprint "tensor_coproduct_of_units_inverts"]
theorem isIso_map_whiskerLeft_of_coproduct_units {C E I : Type*} [Category* C]
    [MonoidalCategory C] [Category* E] (H : C ⥤ E) {G : C} (ι : I → (𝟙_ C ⟶ G))
    (hG : IsColimit (Cofan.mk G ι)) {K K' : C} (g : K ⟶ K') (hg : IsIso (H.map g))
    [PreservesColimit (Discrete.functor fun _ : I => 𝟙_ C) (tensorRight K)]
    [PreservesColimit (Discrete.functor fun _ : I => 𝟙_ C) (tensorRight K')]
    [PreservesColimitsOfShape (Discrete I) H] :
    IsIso (H.map (G ◁ g)) := by
  have h1 := isColimitCofanMkObjOfIsColimit H _ _
    (isColimitCofanMkObjOfIsColimit (tensorRight K) _ _ hG)
  have h2 := isColimitCofanMkObjOfIsColimit H _ _
    (isColimitCofanMkObjOfIsColimit (tensorRight K') _ _ hG)
  have h3 : IsIso (H.map (𝟙_ C ◁ g)) := by
    rw [id_whiskerLeft, H.map_comp, H.map_comp]
    infer_instance
  refine isIso_of_cofan_isos _ h1 _ h2 (fun _ => H.map (𝟙_ C ◁ g)) _ fun i => ?_
  change H.map (ι i ▷ K) ≫ H.map (G ◁ g) = H.map (𝟙_ C ◁ g) ≫ H.map (ι i ▷ K')
  rw [← H.map_comp, ← H.map_comp, whisker_exchange]

end HodgeAtoms
