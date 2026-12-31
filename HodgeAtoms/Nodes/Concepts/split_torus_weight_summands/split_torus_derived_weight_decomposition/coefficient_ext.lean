module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.coproduct_coordinates

public section
open CategoryTheory Limits
namespace HodgeAtoms

universe w

/-- The coefficients of an invertible action detect equality after pulling
back along the projection and any further coproduct-preserving functor. -/
theorem coactionProjector_ext {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasZeroMorphisms C] [Abelian E] [IsGrothendieckAbelian.{w} E]
    {I : Type w} [DecidableEq I] [HasProductsOfShape I E]
    {L : C ⥤ D} {U : D ⥤ C} (a : L ⊣ U) (F : D ⥤ E)
    [(L ⋙ F).PreservesZeroMorphisms] [PreservesColimitsOfShape (Discrete I) (L ⋙ F)]
    {X : C} (j : I → (X ⟶ U.obj (L.obj X))) (hj : IsColimit (Cofan.mk _ j))
    (p : I → (U.obj (L.obj X) ⟶ X))
    (hp : ∀ i k, j i ≫ p k = if i = k then 𝟙 X else 0)
    (α : L.obj X ⟶ L.obj X) [IsIso α] (e : I → (X ⟶ X))
    (he : ∀ i, e i = a.homEquiv X (L.obj X) α ≫ p i)
    {W : E} (f g : W ⟶ F.obj (L.obj X))
    (h : ∀ i, f ≫ F.map (L.map (e i)) = g ≫ F.map (L.map (e i))) : f = g := by
  let δ := a.homEquiv X (L.obj X) α
  let G := L ⋙ F
  have hδ : L.map δ ≫ a.counit.app (L.obj X) = α :=
    (a.homEquiv_counit X _ δ).symm.trans (Equiv.symm_apply_apply _ α)
  have hm : Mono (G.map δ) := mono_of_mono_fac
    (show G.map δ ≫ F.map (a.counit.app (L.obj X)) = F.map α from
      (F.map_comp _ _).symm.trans (congrArg F.map hδ))
  apply (cancel_mono (G.map δ)).mp
  refine coproduct_coefficient_ext (fun i => G.map (j i))
    (isColimitCofanMkObjOfIsColimit G _ j hj) (fun k => G.map (p k)) ?_ _ _ ?_
  · intro i k
    rw [← G.map_comp, hp]
    split <;> simp
  · intro i
    rw [Category.assoc, Category.assoc g, ← G.map_comp]
    have hi : f ≫ G.map (e i) = g ≫ G.map (e i) := h i
    rw [he] at hi
    exact hi

end HodgeAtoms
