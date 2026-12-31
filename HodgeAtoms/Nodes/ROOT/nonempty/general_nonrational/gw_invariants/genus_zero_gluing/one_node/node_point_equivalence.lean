module
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Groupoid.Basic
public section
open CategoryTheory
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- A comparison respecting the points of two groupoids of sections is an equivalence
if arrows lift uniquely on both sides and the source realizes the target sections. -/
theorem nodePointEquivalence {X Y Z C : Type*} [Category* X] [Category* Y] [Category* Z]
    [Category* C] [IsGroupoid Y] (F : X ⥤ Y) (p : X ⥤ Z) (q : Y ⥤ Z)
    (e : F ⋙ q ≅ p) (K : Z ⥤ C) (S : C)
    (a : ∀ x, S ⟶ K.obj (p.obj x)) (b : ∀ y, S ⟶ K.obj (q.obj y))
    (ha : ∀ x x' (g : p.obj x ⟶ p.obj x'), a x ≫ K.map g = a x' →
      ∃! f : x ⟶ x', p.map f = g)
    (hb : ∀ y y' (g : q.obj y ⟶ q.obj y'), b y ≫ K.map g = b y' →
      ∃! f : y ⟶ y', q.map f = g)
    (na : ∀ {x x'} (f : x ⟶ x'), a x ≫ K.map (p.map f) = a x')
    (nb : ∀ {y y'} (f : y ⟶ y'), b y ≫ K.map (q.map f) = b y')
    (he : ∀ x, b (F.obj x) ≫ K.map (e.hom.app x) = a x)
    (hs : ∀ y, ∃ (x : X) (g : q.obj y ⟶ p.obj x), b y ≫ K.map g = a x) :
    F.IsEquivalence := by
  have hi {y y' : Y} {f g : y ⟶ y'} (h : q.map f = q.map g) : f = g :=
    (hb _ _ _ (nb g)).unique h rfl
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro x x' f g h
    apply (ha _ _ _ (na g)).unique _ rfl
    apply (cancel_epi (e.hom.app x)).mp
    rw [← e.hom.naturality, ← e.hom.naturality, Functor.comp_map, Functor.comp_map, h]
  · intro x x' f
    have eq : a x ≫ K.map (e.inv.app x ≫ q.map f ≫ e.hom.app x') = a x' := by
      erw [← he x, K.map_comp, K.map_comp, Category.assoc, ← Category.assoc (K.map _),
        ← K.map_comp, e.hom_inv_id_app, K.map_id ((F ⋙ q).obj x), Category.id_comp,
        ← Category.assoc, nb, he]
    obtain ⟨g,hg,-⟩ := ha _ _ _ eq
    refine ⟨g,hi ?_⟩
    apply (cancel_mono (e.hom.app x')).mp
    change (F ⋙ q).map g ≫ _ = _
    rw [e.hom.naturality, hg, ← Category.assoc, e.hom_inv_id_app, Category.id_comp]
  · intro y
    obtain ⟨x,g,hg⟩ := hs y
    have eq : b y ≫ K.map (g ≫ e.inv.app x) = b (F.obj x) := by
      erw [K.map_comp, ← Category.assoc, hg, ← he, Category.assoc, ← K.map_comp,
        e.hom_inv_id_app, K.map_id ((F ⋙ q).obj x), Category.comp_id]
    obtain ⟨f,-⟩ := (hb _ _ _ eq).exists
    exact ⟨x, ⟨(asIso f).symm⟩⟩

end HodgeAtoms.Stack
