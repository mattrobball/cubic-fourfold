module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Sections
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

public section

open CategoryTheory AlgebraicGeometry CategoryTheory.MonoidalCategory Opposite
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- The exterior power of a morphism of sheaves sends the local wedge of a family of
sections to the local wedge of the image family. -/
theorem exteriorPower_map_exteriorPowerMk {X : Scheme.{u}} {F G : X.Modules} (φ : F ⟶ G)
    (n : ℕ) (W : X.Opens) (m : Fin n → Γ(F, W)) :
    AlgebraicGeometry.Scheme.Modules.Hom.app
        ((SheafOfModules.exteriorPower X.sheaf n).map φ) W
        (SheafOfModules.exteriorPowerMk F (R := X.sheaf) (op W) m) =
      SheafOfModules.exteriorPowerMk G (R := X.sheaf) (op W) (φ.app W ∘ m) := by
  exact SheafOfModules.exteriorPower_map_val_app_mk n φ (op W) m

end HodgeAtoms
