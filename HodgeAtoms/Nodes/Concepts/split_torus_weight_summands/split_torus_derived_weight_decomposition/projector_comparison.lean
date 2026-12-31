module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products

public section
open CategoryTheory Limits
namespace HodgeAtoms

/-- Compare a coefficient of a coaction through a pullback comparison.
It suffices to compare the adjoints on the individual coproduct injections. -/
theorem coactionProjector_comparison
    {C D E B : Type*} [Category* C] [Category* D] [Category* E] [Category* B]
    {I : Type*} (F : C ⥤ E) (G : D ⥤ B) (L : C ⥤ D) {P : E ⥤ B} {R : B ⥤ E}
    (adj : P ⊣ R) (c : F ⋙ P ⟶ L ⋙ G)
    {X T : C} {Y : E} (v : F.obj X ≅ Y)
    (j : I → (X ⟶ T)) (hj : IsColimit (Cofan.mk (F.obj T) (fun a => F.map (j a))))
    (δ : X ⟶ T) (t : L.obj T ⟶ L.obj X)
    (b : G.obj (L.obj X) ⟶ P.obj Y)
    (β : P.obj Y ⟶ P.obj Y) (s : I → (P.obj Y ⟶ P.obj Y))
    (hβ : P.map v.hom ≫ β = c.app X ≫ G.map (L.map δ ≫ t) ≫ b)
    (hs : ∀ a, P.map v.hom ≫ s a = c.app X ≫ G.map (L.map (j a) ≫ t) ≫ b)
    (p : T ⟶ X) (q : R.obj (P.obj Y) ⟶ Y)
    (hp : ∀ a, F.map (j a ≫ p) ≫ v.hom =
      v.hom ≫ adj.homEquiv Y (P.obj Y) (s a) ≫ q) :
    F.map (δ ≫ p) ≫ v.hom = v.hom ≫ adj.homEquiv Y (P.obj Y) β ≫ q := by
  let m := adj.homEquiv (F.obj T) (P.obj Y) (c.app T ≫ G.map t ≫ b)
  have hm (f : X ⟶ T) (z : P.obj Y ⟶ P.obj Y)
      (hz : P.map v.hom ≫ z = c.app X ≫ G.map (L.map f ≫ t) ≫ b) :
      F.map f ≫ m = v.hom ≫ adj.homEquiv Y (P.obj Y) z := by
    have h : P.map (F.map f) ≫ c.app T = c.app X ≫ G.map (L.map f) := c.naturality f
    dsimp only [m]
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, hz,
      G.map_comp, ← Category.assoc, h]
    simp only [Category.assoc]
  have hq : F.map p ≫ v.hom = m ≫ q := by
    refine Cofan.IsColimit.hom_ext hj _ _ fun a => ?_
    change F.map (j a) ≫ F.map p ≫ v.hom = F.map (j a) ≫ m ≫ q
    rw [← F.map_comp_assoc, hp, ← Category.assoc (F.map (j a)), hm _ _ (hs a),
      Category.assoc]
  rw [F.map_comp, Category.assoc, hq, ← Category.assoc, hm _ _ hβ, Category.assoc]

end HodgeAtoms
