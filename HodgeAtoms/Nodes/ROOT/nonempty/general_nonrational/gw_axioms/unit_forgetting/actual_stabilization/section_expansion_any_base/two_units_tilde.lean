module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Modules.Unit
public import TauCeti.AlgebraicGeometry.Modules.Biprod
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits

/-- The sheaf attached to the rank two free module is the sum of two units. -/
theorem twoUnits_specTilde (R : CommRingCat.{u}) :
    Nonempty (tilde (ModuleCat.of R (R × R)) ≅
      Scheme.Modules.unit (Spec R) ⊞ Scheme.Modules.unit (Spec R)) := by
  let F := tilde.functor R
  let M := ModuleCat.of R R
  have : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  let e : F.obj M ≅ Scheme.Modules.unit (Spec R) := tildeSelf
  exact ⟨F.mapIso (ModuleCat.biprodIsoProd M M).symm ≪≫ F.mapBiprod M M ≪≫
    biprod.mapIso e e⟩

end HodgeAtoms.Stack
