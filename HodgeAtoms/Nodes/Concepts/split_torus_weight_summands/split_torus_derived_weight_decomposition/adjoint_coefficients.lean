module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_comparison

public section
open CategoryTheory Limits
namespace HodgeAtoms

/-- A functor commuting with two left adjoints carries the coefficients of
an endomorphism to the coefficients of its conjugate, provided the transposed
basis is a coproduct preserved by the functor. -/
theorem adjoint_coefficient_transfer
    {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
    [HasZeroMorphisms C] [HasZeroMorphisms E]
    {I : Type*} [DecidableEq I] (χ : I)
    {L : C ⥤ D} {U : D ⥤ C} (a : L ⊣ U)
    {P : E ⥤ B} {R : B ⥤ E} (adj : P ⊣ R)
    (F : C ⥤ E) (G : D ⥤ B) [F.PreservesZeroMorphisms]
    [PreservesColimitsOfShape (Discrete I) F] (c : F ⋙ P ≅ L ⋙ G)
    (X : C) (s : I → (L.obj X ⟶ L.obj X))
    (h : IsColimit (Cofan.mk (U.obj (L.obj X)) (fun i => a.homEquiv X (L.obj X) (s i))))
    (p : U.obj (L.obj X) ⟶ X) (q : R.obj (P.obj (F.obj X)) ⟶ F.obj X)
    (hp : ∀ i, a.homEquiv X (L.obj X) (s i) ≫ p = if i = χ then 𝟙 X else 0)
    (hq : ∀ i, adj.homEquiv (F.obj X) (P.obj (F.obj X))
      (c.hom.app X ≫ G.map (s i) ≫ c.inv.app X) ≫ q = if i = χ then 𝟙 _ else 0)
    (β : L.obj X ⟶ L.obj X) :
    F.map (a.homEquiv X (L.obj X) β ≫ p) = adj.homEquiv (F.obj X) (P.obj (F.obj X))
      (c.hom.app X ≫ G.map β ≫ c.inv.app X) ≫ q := by
  let j (i : I) := a.homEquiv X (L.obj X) (s i)
  let z (i : I) := c.hom.app X ≫ G.map (s i) ≫ c.inv.app X
  have ht (f : L.obj X ⟶ L.obj X) :
      L.map (a.homEquiv X (L.obj X) f) ≫ a.counit.app (L.obj X) = f :=
    (a.homEquiv_counit X _ (a.homEquiv X _ f)).symm.trans (Equiv.symm_apply_apply _ f)
  have hh := coactionProjector_comparison F G L adj c.hom (Iso.refl (F.obj X))
    j (isColimitCofanMkObjOfIsColimit F _ j h) (a.homEquiv X (L.obj X) β)
    (a.counit.app (L.obj X)) (c.inv.app X) (c.hom.app X ≫ G.map β ≫ c.inv.app X)
    z (by rw [ht, Iso.refl_hom, P.map_id, Category.id_comp])
    (fun i => by simp only [j, z, ht, Iso.refl_hom, P.map_id, Category.id_comp])
    p q (fun i => by
      dsimp only [j, z]
      rw [hp, hq]
      split <;> simp)
  simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp] using hh

end HodgeAtoms
