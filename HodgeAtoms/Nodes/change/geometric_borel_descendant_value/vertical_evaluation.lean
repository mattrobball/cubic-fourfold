module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.strict_lift_of_evaluation

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

universe u v w z

/-- The values of a lift at a compatible family of sections form a
contravariant diagram. Its arrows are characterized by evaluation. -/
theorem StrictEvaluation.sectionFunctor {C : Type*} [Category C] {D : Type*} [Category D]
    {K : Cᵒᵖ ⥤ Cat.{w,z}} {β : D ⥤ C} {E B : Type*} [Category E] [Category B]
    {p : E ⥤ B} (V : StrictEvaluation K β p) (L : StrictLiftData K β)
    (hK : ∀ c, IsGroupoid (K.obj c)) :
    ∃ (T : Dᵒᵖ ⥤ E) (i : ∀ a, T.obj (op a) ≅ (V.ev a).obj (L.pt a)),
      (∀ a, ∃ h, (i a).hom = eqToHom h) ∧
      ∀ {a b} (f : a ⟶ b),
        T.map f.op ≫ (i a).hom ≫ (V.ev a).map (L.hom f) = (i b).hom ≫ V.θ f (L.pt b) := by
  let m {a b : D} (f : a ⟶ b) := V.θ f (L.pt b) ≫ inv ((V.ev a).map (L.hom f))
  have hm {a b : D} (f : a ⟶ b) : m f ≫ (V.ev a).map (L.hom f) = V.θ f (L.pt b) := by
    simp [m]
  have hid (a : D) : m (𝟙 a) = 𝟙 _ := by
    apply (cancel_mono ((V.ev a).map (L.hom (𝟙 a)))).mp
    rw [hm, V.θ_id, L.hom_id, eqToHom_map, Category.id_comp]
  have hcomp {a b c : D} (f : a ⟶ b) (g : b ⟶ c) : m (f ≫ g) = m g ≫ m f := by
    apply (cancel_mono ((V.ev a).map (L.hom (f ≫ g)))).mp
    rw [hm, V.θ_comp, L.hom_comp, (V.ev a).map_comp, (V.ev a).map_comp, eqToHom_map,
      Category.assoc, ← Category.assoc (m f), hm, ← Category.assoc (V.θ f _),
      ← V.θ_nat, Category.assoc ((V.ev b).map _), ← Category.assoc (m g) ((V.ev b).map _), hm]
  let T : Dᵒᵖ ⥤ E :=
    { obj := fun a => (V.ev a.unop).obj (L.pt a.unop)
      map := fun f => m f.unop
      map_id := fun a => hid a.unop
      map_comp := fun f g => hcomp g.unop f.unop }
  refine ⟨T, fun _ => Iso.refl _, fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro a b f
  simp only [Iso.refl_hom, Category.id_comp]
  exact hm f

end HodgeAtoms.Stack
