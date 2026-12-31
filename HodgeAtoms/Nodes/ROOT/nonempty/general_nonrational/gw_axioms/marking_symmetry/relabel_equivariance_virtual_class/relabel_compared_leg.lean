module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Functor.Category

public section

set_option autoImplicit false

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Let `P : M ⥤ B`, `R : M ⥤ M` and `T : B ⥤ B` be functors with a natural isomorphism `E`
from `R` followed by `P` to `P` followed by `T`. Let `l : x ≅ X`, `l' : y ≅ Y` and
`u : R X ≅ Y` be isomorphisms in `M`, and `p : P X ≅ a`, `p' : P Y ≅ b` and `i : T a ≅ b`
isomorphisms in `B`, such that `E` at `X` is `P u`, then `p'`, then `i⁻¹`, then `T p⁻¹`.
Then there is an isomorphism `j : R x ≅ y` such that `P j`, then `P l'`, then `p'` equals
`E` at `x`, then `T` of `P l` followed by `p`, then `i`. -/
theorem relabelComparedLeg
    {M B : Type*} [Category* M] [Category* B]
    (P : M ⥤ B) (R : M ⥤ M) (T : B ⥤ B) (E : R ⋙ P ≅ P ⋙ T)
    {x y X Y : M} {a b : B}
    (l : x ≅ X) (l' : y ≅ Y) (u : R.obj X ≅ Y)
    (p : P.obj X ≅ a) (p' : P.obj Y ≅ b) (i : T.obj a ≅ b)
    (h : E.hom.app X = P.map u.hom ≫ p'.hom ≫ i.inv ≫ T.map p.inv) :
    ∃ j : R.obj x ≅ y,
      P.map j.hom ≫ (P.mapIso l' ≪≫ p').hom =
        E.hom.app x ≫ T.map (P.mapIso l ≪≫ p).hom ≫ i.hom := by
  refine ⟨R.mapIso l ≪≫ u ≪≫ l'.symm, ?_⟩
  have he : P.map (R.map l.hom) ≫ E.hom.app X =
      E.hom.app x ≫ T.map (P.map l.hom) := E.hom.naturality l.hom
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (E.hom.app x), ← he, h]
  simp only [Category.assoc, Iso.inv_hom_id_map_assoc,
    Category.comp_id, Iso.inv_hom_id]

end HodgeAtoms.Stack
