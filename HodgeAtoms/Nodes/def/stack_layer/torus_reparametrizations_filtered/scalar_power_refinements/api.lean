module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
public import Mathlib.CategoryTheory.Filtered.Basic

public section

open AlgebraicGeometry CategoryTheory Opposite

universe u v

namespace HodgeAtoms.TorusReparametrizations

/-- A directed system of isogenies of a split torus onto itself defines a functor to its
reparametrizations. Its undercategories are filtered as soon as every isogeny from a split torus
is refined by the system, and two such refinements are equalized later in the system. -/
theorem exists_functor_of_isogeny_system {S : Scheme.{u}} {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) (P : Type v) [Preorder P] [IsDirectedOrder P] [Nonempty P]
    (ρ : P → (T ⟶ T)) (hρ : ∀ a, TauCeti.GroupScheme.IsIsogeny (ρ a))
    (c : ∀ a b : P, a ≤ b → (T ⟶ T)) (hc : ∀ a b h, c a b h ≫ ρ a = ρ b)
    (c_id : ∀ a, c a a le_rfl = 𝟙 T)
    (c_comp : ∀ a b d (h : a ≤ b) (h' : b ≤ d), c b d h' ≫ c a b h = c a d (h.trans h'))
    (hmax : ∀ {T1 : Grp (Over S)} (ρ1 : T1 ⟶ T), IsSplitTorusOver T1 →
      TauCeti.GroupScheme.IsIsogeny ρ1 →
      ∃ a, ∃ b1 : T ⟶ T1, b1 ≫ ρ1 = ρ a)
    (heq : ∀ {T1 : Grp (Over S)} (ρ1 : T1 ⟶ T), IsSplitTorusOver T1 →
      TauCeti.GroupScheme.IsIsogeny ρ1 → ∀ (a : P) (f g : T ⟶ T1), f ≫ ρ1 = ρ a →
      g ≫ ρ1 = ρ a → ∃ (b : P) (h : a ≤ b), c a b h ≫ f = c a b h ≫ g) :
    ∃ E : P ⥤ TorusReparametrizations T,
      (∀ i, IsFiltered (StructuredArrow i E)) ∧
      ∀ a, ∃ e : (E.obj a).source ≅ T,
        ∀ (U : Over S) (g : (yonedaGrp.obj T).obj (op U)),
          ((E.obj a).overTarget.app (op U))
            ((yonedaGrp.map e.inv ≫ (E.obj a).presheafIso.inv).app (op U) g) =
            (yonedaGrp.map (ρ a)).app (op U) g := by
  let X : P → ObjectProperty.FullSubcategory (C := Over T)
      (fun r => IsSplitTorusOver r.left ∧ TauCeti.GroupScheme.IsIsogeny r.hom) :=
    fun a => ⟨Over.mk (ρ a), hT, hρ a⟩
  let t : ∀ a b : P, a ≤ b → (X b ⟶ X a) :=
    fun a b h => ObjectProperty.homMk (Over.homMk (c a b h) (hc a b h))
  let E : P ⥤ TorusReparametrizations T :=
    { obj := fun a => op (X a)
      map := fun {a b} h => (t a b (leOfHom h)).op
      map_id := fun a => Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
        (Over.OverMorphism.ext (c_id a)))
      map_comp := fun {a b d} h h' => Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
        (Over.OverMorphism.ext (c_comp a b d (leOfHom h) (leOfHom h')).symm)) }
  refine ⟨E, fun i => ?_, fun a => ?_⟩
  · obtain ⟨⟨r, hr1, hr2⟩⟩ := i
    let i : TorusReparametrizations T := op ⟨r, hr1, hr2⟩
    change IsFiltered (StructuredArrow i E)
    let obj : ∀ (a : P) (b : T ⟶ r.left), b ≫ r.hom = ρ a → StructuredArrow i E :=
      fun a b w => StructuredArrow.mk (Y := a)
        (show i ⟶ E.obj a from (ObjectProperty.homMk (Over.homMk b w)).op)
    have hsurj : ∀ Y : StructuredArrow i E, ∃ (a : P) (b : T ⟶ r.left) (w : b ≫ r.hom = ρ a),
        Y = obj a b w := by
      intro Y
      refine ⟨Y.right, Y.hom.unop.hom.left, Over.w Y.hom.unop.hom, ?_⟩
      exact StructuredArrow.eq_mk Y
    have hmor : ∀ (a d : P) (h : a ≤ d) (b : T ⟶ r.left) (w : b ≫ r.hom = ρ a)
        (b' : T ⟶ r.left) (w' : b' ≫ r.hom = ρ d), c a d h ≫ b = b' →
        Nonempty (obj a b w ⟶ obj d b' w') := by
      intro a d h b w b' w' e
      exact ⟨StructuredArrow.homMk (homOfLE h) (Quiver.Hom.unop_inj (ObjectProperty.hom_ext _
        (Over.OverMorphism.ext e)))⟩
    have hne : Nonempty (StructuredArrow i E) := by
      obtain ⟨a, b, w⟩ := hmax r.hom hr1 hr2
      exact ⟨obj a b w⟩
    have hcocone : ∀ Y Z : StructuredArrow i E, ∃ W : StructuredArrow i E,
        Nonempty (Y ⟶ W) ∧ Nonempty (Z ⟶ W) := by
      intro Y Z
      obtain ⟨a1, b1, w1, rfl⟩ := hsurj Y
      obtain ⟨a2, b2, w2, rfl⟩ := hsurj Z
      obtain ⟨d, h1, h2⟩ := exists_ge_ge a1 a2
      obtain ⟨e, h3, he⟩ := heq r.hom hr1 hr2 d (c a1 d h1 ≫ b1) (c a2 d h2 ≫ b2)
        (by rw [Category.assoc, w1, hc]) (by rw [Category.assoc, w2, hc])
      have e1 : c a1 e (h1.trans h3) ≫ b1 = c d e h3 ≫ c a1 d h1 ≫ b1 := by
        rw [← Category.assoc, c_comp]
      have e2 : c a2 e (h2.trans h3) ≫ b2 = c d e h3 ≫ c a2 d h2 ≫ b2 := by
        rw [← Category.assoc, c_comp]
      have w : (c a1 e (h1.trans h3) ≫ b1) ≫ r.hom = ρ e := by
        rw [Category.assoc, w1, hc]
      exact ⟨obj e _ w, hmor _ _ (h1.trans h3) _ _ _ _ rfl,
        hmor _ _ (h2.trans h3) _ _ _ _ (e2.trans (he.symm.trans e1.symm))⟩
    have : IsFilteredOrEmpty (StructuredArrow i E) :=
      { cocone_objs := fun Y Z => by
          obtain ⟨W, ⟨f⟩, ⟨g⟩⟩ := hcocone Y Z
          exact ⟨W, f, g, trivial⟩
        cocone_maps := fun Y Z f g => by
          have h : f = g := StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)
          exact ⟨Z, 𝟙 Z, by rw [h]⟩ }
    exact { nonempty := hne }
  · refine ⟨Iso.refl T, fun U g => ?_⟩
    rfl

end HodgeAtoms.TorusReparametrizations
