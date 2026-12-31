module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Limits

/-!
# Fibre products of sheaves of sets are sheaves

For a Grothendieck topology `J` on a category `C`, the fibre product, taken in presheaves of
sets, of two sheaves over a third is again a sheaf.
-/

@[expose] public section

open CategoryTheory Limits

namespace HodgeAtoms

namespace Stack

universe w v u

/-- The fibre product, taken in presheaves of sets, of two `J`-sheaves `X ⟶ Z ⟵ Y` over a
`J`-sheaf `Z` is a `J`-sheaf. -/
@[blueprint "def.stack_layer.alg_space_pullback.is_sheaf"]
theorem isSheaf_pullback {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {X Y Z : Cᵒᵖ ⥤ Type w} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hX : Presheaf.IsSheaf J X) (hY : Presheaf.IsSheaf J Y) (hZ : Presheaf.IsSheaf J Z) :
    Presheaf.IsSheaf J (pullback f g) := by
  let f' : (⟨X, hX⟩ : Sheaf J (Type w)) ⟶ ⟨Z, hZ⟩ := ⟨f⟩
  let g' : (⟨Y, hY⟩ : Sheaf J (Type w)) ⟶ ⟨Z, hZ⟩ := ⟨g⟩
  have e : (sheafToPresheaf J (Type w)).obj (pullback f' g') ≅ pullback f g :=
    PreservesPullback.iso (sheafToPresheaf J (Type w)) f' g'
  exact (Presheaf.isSheaf_of_iso_iff e).1 (pullback f' g').property

end Stack

end HodgeAtoms
