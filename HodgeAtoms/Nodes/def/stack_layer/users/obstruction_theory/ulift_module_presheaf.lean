module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.Grp.Ulift

/-!
# Universe lift of a presheaf of modules

Generalisation to all universes of the old `uliftModulePresheaf` (stated there for categories in
`Type 1`, rings in `RingCat.{1}` and a lift from universe 0 to universe 1).
-/

@[expose] public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

universe w v v₁ u₁ u

/-- For a presheaf of rings `R` on a category `C` and a presheaf of `R`-modules `P` with values in
universe `v`, the presheaf of `R`-modules with values in universe `max v w` whose module at each
object is `ULift (P(A))` (with the `R(A)`-action transported along `ULift`) and whose restriction
maps are those of `P` applied under `ULift`. Its underlying presheaf of abelian groups is that of
`P` followed by the universe lift `AddCommGrpCat.uliftFunctor`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.ulift_module_presheaf"]
def uliftModulePresheaf {C : Type u₁} [Category.{v₁} C] (R : Cᵒᵖ ⥤ RingCat.{u})
    (P : PresheafOfModules.{v} R) : PresheafOfModules.{max v w} R := by
  let Q := P.presheaf ⋙ AddCommGrpCat.uliftFunctor.{w, v}
  letI : ∀ A, Module (R.obj A) (Q.obj A) := by
    intro A
    change Module _ (ULift (P.obj A))
    infer_instance
  exact PresheafOfModules.ofPresheaf Q (fun {A B} f r m => by
    change ULift.up (P.map f (r • m.down)) = ULift.up (_ • P.map f m.down)
    congr 1
    exact (P.map f).hom.map_smul r m.down)

end HodgeAtoms.Stack
