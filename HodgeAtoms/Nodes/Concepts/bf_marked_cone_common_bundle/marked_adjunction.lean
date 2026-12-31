module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Adjunction.Basic

public section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v u' v'

/-- For an adjunction `L ⊣ R` whose unit at `M` is invertible and an isomorphism
`e : L.obj M ≅ Y`, there is an isomorphism `c : R.obj Y ≅ M` whose inverse,
sent by `L` and composed with the counit at `Y`, equals `e`. -/
theorem markedAdjunctionIso
    {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
    (L : B ⥤ A) (R : A ⥤ B) (adj : L ⊣ R) (M : B)
    [IsIso (adj.unit.app M)] (Y : A) (e : L.obj M ≅ Y) :
    ∃ c : R.obj Y ≅ M, L.map c.inv ≫ adj.counit.app Y = e.hom := by
  refine ⟨(asIso (adj.unit.app M) ≪≫ R.mapIso e).symm, ?_⟩
  simp only [Iso.symm_inv, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  have hnat : L.map (R.map e.hom) ≫ adj.counit.app Y =
      adj.counit.app (L.obj M) ≫ e.hom :=
    adj.counit.naturality e.hom
  rw [hnat, ← Category.assoc, adj.left_triangle_components, Category.id_comp]

end HodgeAtoms.Stack
