module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.transport

public section
open CategoryTheory
namespace HodgeAtoms

/-- Change the endpoints of the marked section comparison to the two atlas routes. -/
theorem mixedMarkedOverlap {I Q B S D : Type*} [Category* I] [Category* Q]
    [Category* B] [Category* S] [Category* D]
    (A : I ⥤ Q) (q : Q ⥤ D) (p : I ⥤ S) (n : S ⥤ D) (c : B ⥤ D)
    (β : ∀ i, q.obj (A.obj i) ⟶ n.obj (p.obj i))
    {a b b' : I} (h : b = b') {s t t' : S} {x y z z' : B}
    (α : n.obj (p.obj a) ⟶ q.obj (A.obj a)) (f : A.obj a ⟶ A.obj b)
    (l : p.obj b' ⟶ t) (m : s ⟶ t') (w : s ⟶ p.obj a) (v : p.obj a ⟶ t')
    (hv : w ≫ v = m)
    (u : n.obj t ⟶ c.obj x) (u' : n.obj t' ⟶ c.obj y)
    (j : x ⟶ z) (k : y ⟶ z') (δ : z' ⟶ z)
    (he : (α ≫ q.map f ≫ β b) ≫ n.map (p.map (eqToHom h) ≫ l) ≫ u ≫ c.map j =
      n.map v ≫ u' ≫ c.map (k ≫ δ)) :
    n.map w ≫ α ≫ q.map (f ≫ A.map (eqToHom h)) ≫ β b' ≫ n.map l ≫ u ≫ c.map j =
      (n.map m ≫ u' ≫ c.map k) ≫ c.map δ := by
  subst b' m
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.assoc, Functor.map_comp] at he ⊢
  rw [he]
end HodgeAtoms
