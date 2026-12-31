module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_principal
import all HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_principal
import all HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
import all HodgeAtoms.Nodes.def.stack_layer.of_alg_space
import all HodgeAtoms.Nodes.def.stack_layer.stack_over.of_alg_space

/-! # API for `principalCoverPointObj`

The defining equations of `principalCoverPointObj`, proved here where the sealed
body is visible.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S0" => Spec (CommRingCat.of ℂ)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0, 0} (Fin 1))

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v d)
variable {Q : StackOver S0}
variable (q : StackOver.Hom Q (quotientStackOver (G).X (Over.mk (𝟙 S0))))
variable (mz : (a.mixed q).X.toSchPseudofunctor.obj ⟨op S0⟩)
variable (u : Over.mk (𝟙 S0) ⟶ a.pair.torsorObject.E)
variable (hbase : schemeStackObj
    (((StackOver.twoFibreProductSnd q a.classifying).left.app ⟨op S0⟩).toFunctor.obj mz) =
  u.left ≫ a.pair.torsorObject.π.left)

/-- The projection of `principalCoverPointObj` lands on the given object of the
mixed stage. -/
theorem principalCoverPointObj_mixed_obj :
    ((Over.Hom.left (a.principalProjection q)).app ⟨op S0⟩).toFunctor.obj
      (principalCoverPointObj a q mz u hbase) = mz := by
  rfl

/-- The second fibre component of `principalCoverPointObj`, as seen from the
total category of the cover over a test scheme, is the scheme map of `u`. -/
theorem principalCoverPointObj_fiber_snd_down_as :
    (⟨S0, principalCoverPointObj a q mz u hbase⟩ :
      Pseudofunctor.CoGrothendieck (a.principalCover q).toOver.left.toSchPseudofunctor).fiber.snd.down.as =
        u.left := by
  rfl

end HodgeAtoms
