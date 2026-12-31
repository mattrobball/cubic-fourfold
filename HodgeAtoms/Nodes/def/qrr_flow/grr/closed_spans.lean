module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.natural_descent

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- Compatible spans on a category restrict to a full subcategory closed under the source objects of the covering arrows, when the fixed vertex has a universal restriction. -/
theorem qrrClosedSpans {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) [L.Full] [L.Faithful]
    (P : MorphismProperty D) (A : D) (d : D → D)
    (p : ∀ x, d x ⟶ x) (r : ∀ x, d x ⟶ A)
    (lift : ∀ {x y} (f : x ⟶ y), ∃ m : d x ⟶ d y, m ≫ p y = p x ≫ f ∧ m ≫ r y = r x)
    (res : ∀ x : C, ∃ (y : C) (e : L.obj y ≅ d (L.obj x)), P (e.hom ≫ p (L.obj x)))
    (a : C) (b : L.obj a ⟶ A)
    (ha : ∀ (x : C) (f : L.obj x ⟶ A), ∃! g : x ⟶ a, L.map g ≫ b = f) :
    ∃ (t : C → C) (q : ∀ x, t x ⟶ x) (s : ∀ x, t x ⟶ a),
      (∀ x, P (L.map (q x))) ∧
      ∀ {x y} (f : x ⟶ y), ∃ m : t x ⟶ t y, m ≫ q y = q x ≫ f ∧ m ≫ s y = s x := by
  choose t e he using res
  let q := fun x => L.preimage ((e x).hom ≫ p (L.obj x))
  let s := fun x => (ha (t x) ((e x).hom ≫ r (L.obj x))).choose
  have hq (x) : L.map (q x) = (e x).hom ≫ p (L.obj x) := L.map_preimage _
  have hs (x) : L.map (s x) ≫ b = (e x).hom ≫ r (L.obj x) :=
    (ha (t x) ((e x).hom ≫ r (L.obj x))).choose_spec.1
  refine ⟨t,q,s,fun x => (hq x).symm ▸ he x,?_⟩
  intro x y f
  obtain ⟨u,hu,hr⟩ := lift (L.map f)
  let m := L.preimage ((e x).hom ≫ u ≫ (e y).inv)
  have hm : L.map m = (e x).hom ≫ u ≫ (e y).inv := L.map_preimage _
  refine ⟨m,L.map_injective ?_,(ha _ ((e x).hom ≫ r (L.obj x))).unique ?_ (hs x)⟩
  · rw [Functor.map_comp, Functor.map_comp, hm, hq, hq]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hu]
  · rw [Functor.map_comp, Category.assoc, hs, hm]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, hr]

end HodgeAtoms
