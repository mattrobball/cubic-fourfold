module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry

universe u

/-- A map of the lifted presheaves of two scheme modules comes from a map of
the original modules, with the same action on every section. -/
theorem uliftModulePresheaf_descend {X : Scheme.{u}} {M N : X.Modules}
    (f : uliftModulePresheaf.{u+1} X.ringCatSheaf.obj M.val ⟶
      uliftModulePresheaf.{u+1} X.ringCatSheaf.obj N.val) :
    ∃ g : M ⟶ N, ∀ (V : X.Opens) (x : Γ(M, V)),
      f.app (op V) (ULift.up x) = ULift.up (g.app V x) := by
  let a (V : X.Opensᵒᵖ) : M.val.obj V →+ N.val.obj V :=
    { toFun x := (f.app V (ULift.up x)).down
      map_add' x y := congrArg ULift.down (map_add (f.app V).hom (ULift.up x) (ULift.up y))
      map_zero' := congrArg ULift.down (map_zero (f.app V).hom) }
  let b : M.val.presheaf ⟶ N.val.presheaf :=
    { app V := AddCommGrpCat.ofHom (a V)
      naturality V W i := by
        ext x
        exact congrArg ULift.down (PresheafOfModules.naturality_apply f i (ULift.up x)) }
  have lin (V : X.Opensᵒᵖ) (r : X.ringCatSheaf.obj.obj V) (x : M.val.obj V) :
      b.app V (r • x) = r • b.app V x :=
    congrArg ULift.down ((f.app V).hom.map_smul r (ULift.up x))
  exact ⟨⟨PresheafOfModules.homMk b lin⟩, fun _ _ => rfl⟩

end HodgeAtoms.Stack
