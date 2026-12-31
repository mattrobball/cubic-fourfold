module

public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.co_grothendieck_comp_ulift
import all HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.co_grothendieck_comp_ulift

public section

open CategoryTheory Opposite Bicategory

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false in
/-- The object and arrow computations for `coGrothendieckCompULift`, bundled: there is an
identification of each object with the point of the same base and fibre, and for every
morphism `φ` the image is the explicit morphism with base `φ.base` and fibre
`ULift.up φ.fiber` after transporting along the endpoint identifications. -/
theorem coGrothendieckCompULift_obj_map {𝒮 : Type u} [Category.{v} 𝒮]
    (F : LocallyDiscrete 𝒮ᵒᵖ ⥤ᵖ Cat.{0, 1}) :
    ∃ hObj : ∀ X : F.CoGrothendieck,
        (coGrothendieckCompULift F).obj X = ⟨X.base, X.fiber⟩,
      ∀ {X Y : F.CoGrothendieck} (φ : X ⟶ Y),
        (coGrothendieckCompULift F).map φ ≫ eqToHom (hObj Y) =
          eqToHom (hObj X) ≫ (⟨φ.base, ULift.up φ.fiber⟩ :
            (⟨X.base, X.fiber⟩ : (F.comp catULift.{1}).CoGrothendieck) ⟶
              ⟨Y.base, Y.fiber⟩) := by
  refine ⟨fun X => rfl, fun {X Y} φ => ?_⟩
  unfold coGrothendieckCompULift
  simp

end HodgeAtoms.Stack
