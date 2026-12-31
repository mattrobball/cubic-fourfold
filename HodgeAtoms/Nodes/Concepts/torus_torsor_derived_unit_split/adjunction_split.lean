module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.EpiMono

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false

/-- If the unit of one adjunction splits on a value `X`, and two adjunctions
are linked by a natural transformation compatible with a comparison `c`, a
modification `e` and a hypothesis `he` on the induced `homEquiv`, then the
`homEquiv` of the second adjunction splits at the isomorphic object `V`. -/
theorem adjunction_split_of_unit
    {A B D E : Type (w + 1)} [Category.{w} A] [Category.{w} B]
      [Category.{w} D] [Category.{w} E] (s : A ⥤ D) (t : B ⥤ E)
      {L : A ⥤ B} {G : B ⥤ A} {F : D ⥤ E} {H : E ⥤ D} (a : L ⊣ G) (b : F ⊣ H)
      {X : A} {U : D} {V : E} (u : U ≅ s.obj X) (v : V ≅ F.obj U)
      (c : F.obj (s.obj X) ⟶ t.obj (L.obj X))
      (e : H.obj (t.obj (L.obj X)) ≅ s.obj (G.obj (L.obj X)))
      (he : ∀ k : L.obj X ⟶ L.obj X,
        b.homEquiv _ _ (c ≫ t.map k) ≫ e.hom = s.map (a.homEquiv _ _ k))
      (hs : Nonempty (SplitMono (a.unit.app X))) :
      Nonempty (SplitMono (b.homEquiv U V v.inv)) := by
  obtain ⟨r⟩ := hs
  specialize he (𝟙 _)
  have ha : a.homEquiv X (L.obj X) (𝟙 _) = a.unit.app X := by
    rw [a.homEquiv_unit, G.map_id]
    exact Category.comp_id _
  rw [t.map_id, Category.comp_id, ha, b.homEquiv_unit, Category.assoc] at he
  have r₁ : SplitMono (b.unit.app (s.obj X)) := by
    refine ⟨H.map c ≫ e.hom ≫ (r.map s).retraction, ?_⟩
    rw [← Category.assoc (H.map c), ← Category.assoc, he]
    exact (r.map s).id
  have r₂ : SplitMono (b.unit.app U) := by
    refine ⟨H.map (F.map u.hom) ≫ r₁.retraction ≫ u.inv, ?_⟩
    rw [← Category.assoc]
    have hnat : b.unit.app U ≫ H.map (F.map u.hom) = u.hom ≫ b.unit.app (s.obj X) :=
      b.unit_naturality u.hom
    rw [hnat, Category.assoc, ← Category.assoc (b.unit.app _), r₁.id, Category.id_comp]
    exact u.hom_inv_id
  have hsm : SplitMono (H.map v.inv) :=
    ⟨H.map v.hom, by rw [← H.map_comp, v.inv_hom_id, H.map_id]⟩
  rw [b.homEquiv_unit]
  exact ⟨r₂.comp hsm⟩

end HodgeAtoms.Stack
