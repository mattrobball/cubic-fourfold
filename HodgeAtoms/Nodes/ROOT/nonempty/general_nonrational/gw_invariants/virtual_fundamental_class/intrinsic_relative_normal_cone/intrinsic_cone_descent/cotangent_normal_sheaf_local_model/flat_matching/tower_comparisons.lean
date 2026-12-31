module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.pullback_boundary
public import StacksFrontier.Algebra.Homology.DerivedCategory.HomEqualDegree

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

universe w

/-- A tower over the refined chart gives the prescribed triangle as soon
as its first two comparisons commute and the boundary agrees in degree
minus one. The middle comparison uses the augmentation counit. -/
theorem chartTriangle_of_tower_comparisons
    {C : Type*} [Category* C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory.{w} E]
    {L : C ⥤ DerivedCategory.{w} E} {R : DerivedCategory.{w} E ⥤ C}
    [R.CommShift ℤ] [R.IsTriangulated] (adj : L ⊣ R)
    {A I : C} {X Y Z B : DerivedCategory.{w} E}
    [IsIso (adj.unit.app A)] [IsIso (adj.unit.app I)]
    [(L.obj I).IsLE (-1)] [X.IsGE 0]
    (i : L.obj A ≅ X) (j : Y ≅ B) (k : L.obj I ≅ Z)
    {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (ht : Triangle.mk f g δ ∈ distTriang _)
    (a : L.obj A ⟶ B) (b : R.obj B ⟶ I) (d : I ⟶ A⟦(1 : ℤ)⟧)
    (ha : i.hom ≫ f ≫ j.hom = a)
    (hb : L.map b ≫ k.hom = adj.counit.app B ≫ j.inv ≫ g)
    (hd : letI := adj.leftAdjointCommShift ℤ
          let H := DerivedCategory.homologyFunctor E (-1)
          H.map (L.map d ≫ (L.commShiftIso 1).hom.app A ≫ i.hom⟦(1 : ℤ)⟧') =
            H.map (k.hom ≫ δ)) :
    Triangle.mk (adj.homEquiv A B a) b d ∈ distTriang C := by
  let := adj.leftAdjointCommShift ℤ
  have hi : IsIso (adj.homEquiv A X i.hom) := by
    rw [Adjunction.homEquiv_apply]
    infer_instance
  have hk : IsIso (adj.homEquiv I Z k.hom) := by
    rw [Adjunction.homEquiv_apply]
    infer_instance
  have hj : IsIso (adj.homEquiv (R.obj B) Y (adj.counit.app B ≫ j.inv)) := by
    rw [Adjunction.homEquiv_apply, Functor.map_comp, adj.right_triangle_components_assoc]
    infer_instance
  refine chartTriangle_of_pullback_boundary adj i.hom (adj.counit.app B ≫ j.inv)
    k.hom ht _ b d ?_ ?_ ?_
  · have h := (adj.homEquiv A B).symm_apply_apply a
    rw [Adjunction.homEquiv_symm_apply] at h
    rw [← Category.assoc, h, ← ha, Category.assoc, Category.assoc, j.hom_inv_id,
      Category.comp_id]
  · rw [hb, Category.assoc]
  · have hx := DerivedCategory.TStructure.t.isGE_shift X 0 1 (-1) (by decide)
    exact Stacks.DerivedCategory.eq_of_isLE_of_isGE_of_homologyFunctor_map_eq (-1) _ _ hd

end HodgeAtoms.Stack
