module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.descend

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry

universe u

/-- The lifted relative differential module is determined by the differentials
of local functions when mapping into another lifted module. -/
theorem chartDifferentialModel_unique {X Y : Scheme.{u}} (p : X ⟶ Y) (N : X.Modules)
    (f g : uliftModulePresheaf.{u+1} X.ringCatSheaf.obj (schemeDifferentialPair p).1.val ⟶
      uliftModulePresheaf.{u+1} X.ringCatSheaf.obj N.val)
    (h : ∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
      f.app (op U) (ULift.up ((schemeDifferentialPair p).2.d x)) =
      g.app (op U) (ULift.up ((schemeDifferentialPair p).2.d x))) : f = g := by
  let M := (schemeDifferentialPair p).1
  obtain ⟨a, ha⟩ := uliftModulePresheaf_descend (M := M) (N := N) f
  obtain ⟨b, hb⟩ := uliftModulePresheaf_descend (M := M) (N := N) g
  have hab : a = b := by
    let α := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} p.base).homEquiv
      Y.sheaf X.sheaf).symm ⟨p.c⟩
    apply (sheafDifferentialPair_universal α N).1
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext U
    apply AddMonoidHom.ext
    intro x
    exact congrArg ULift.down (((ha _ _).symm.trans (h U.unop x)).trans (hb _ _))
  apply PresheafOfModules.hom_ext
  intro V
  ext x
  exact (ha V.unop x.down).trans ((congrArg (fun k : M ⟶ N =>
    ULift.up.{u+1} (k.val.app V x.down)) hab).trans (hb V.unop x.down).symm)

end HodgeAtoms.Stack
