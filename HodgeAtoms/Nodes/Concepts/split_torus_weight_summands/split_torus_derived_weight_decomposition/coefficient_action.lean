module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Adjunction.Basic
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.coproduct_coordinates

public section
open CategoryTheory Limits
namespace HodgeAtoms

universe w

/-- Orthogonality of all coefficients implies the scalar action on each
weight, by checking equality of the two transposes coordinatewise. -/
theorem coactionProjector_equivariance {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [IsGrothendieckAbelian.{w} C] {I : Type w} [DecidableEq I]
    [HasProductsOfShape I C] {L : C ⥤ D} {U : D ⥤ C} (a : L ⊣ U)
    {X : C} (s : I → (L.obj X ⟶ L.obj X))
    (hj : IsColimit (Cofan.mk _ (fun i => a.homEquiv X (L.obj X) (s i))))
    (p : I → (U.obj (L.obj X) ⟶ X))
    (hp : ∀ i k, a.homEquiv X (L.obj X) (s i) ≫ p k = if i = k then 𝟙 X else 0)
    (α : L.obj X ⟶ L.obj X) (e : I → (X ⟶ X))
    (he : ∀ i, e i = a.homEquiv X (L.obj X) α ≫ p i)
    (ho : ∀ i k, e i ≫ e k = if i = k then e i else 0)
    (hs : ∀ i k, s i ≫ L.map (e k) = L.map (e k) ≫ s i) (k : I) :
    α ≫ L.map (e k) = L.map (e k) ≫ s k := by
  let j (i : I) := a.homEquiv X (L.obj X) (s i)
  have hnat (i : I) : U.map (L.map (e k)) ≫ p i = p i ≫ e k := by
    refine Cofan.IsColimit.hom_ext hj _ _ fun l => ?_
    change j l ≫ U.map (L.map (e k)) ≫ p i = j l ≫ p i ≫ e k
    have h : j l ≫ U.map (L.map (e k)) = e k ≫ j l := by
      unfold j
      rw [← a.homEquiv_naturality_right, hs, a.homEquiv_naturality_left]
    rw [← Category.assoc, h, Category.assoc, ← Category.assoc (j l)]
    unfold j
    rw [hp]
    split <;> simp
  apply (a.homEquiv X (L.obj X)).injective
  rw [a.homEquiv_naturality_right, a.homEquiv_naturality_left]
  refine coproduct_coefficient_ext j hj p hp _ _ fun i => ?_
  rw [Category.assoc, hnat, ← Category.assoc, ← he, ho, Category.assoc, hp]
  by_cases h : i = k
  · subst i
    simp
  · simp [h, Ne.symm h]

end HodgeAtoms
