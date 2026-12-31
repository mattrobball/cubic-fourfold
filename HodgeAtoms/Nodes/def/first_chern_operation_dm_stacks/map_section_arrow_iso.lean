module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Comma.Arrow

public section

open CategoryTheory
namespace HodgeAtoms.Stack

/-- Transport an isomorphism of arrows through two functors, allowing
a second change of endpoints in the intermediate category. -/
theorem map_section_arrow_iso {A D E : Type*} [Category A] [Category D] [Category E]
    (H : A ⥤ D) (J : D ⥤ E) {a b c d : A} {x y : D}
    (f : a ⟶ b) (g : c ⟶ d) (k : x ⟶ y)
    (u : Arrow.mk f ≅ Arrow.mk g) (v : Arrow.mk (H.map g) ≅ Arrow.mk k) :
    Nonempty (Arrow.mk (J.map (H.map f)) ≅ Arrow.mk (J.map k)) := by
  let w : Arrow.mk (H.map f) ≅ Arrow.mk (H.map g) := H.mapArrow.mapIso u
  exact ⟨J.mapArrow.mapIso (w ≪≫ v)⟩

end HodgeAtoms.Stack
