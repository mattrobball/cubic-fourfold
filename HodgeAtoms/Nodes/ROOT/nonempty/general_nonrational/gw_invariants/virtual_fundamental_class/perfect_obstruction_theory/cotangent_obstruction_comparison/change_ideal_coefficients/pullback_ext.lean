module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.descend

public section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite AlgebraicGeometry

universe u

/-- For a lifted scheme pullback, testing on sections from the base suffices. -/
theorem chartPullbackModel_ext {X Y : Scheme.{u}} (p : X ⟶ Y) (L : Y.Modules) (N : X.Modules)
    (f g : uliftModulePresheaf.{u+1} X.ringCatSheaf.obj ((Scheme.Modules.pullback p).obj L).val ⟶
      uliftModulePresheaf.{u+1} X.ringCatSheaf.obj N.val)
    (h : ∀ (U : Y.Opens) (x : Γ(L, U)),
      f.app (op (p ⁻¹ᵁ U)) (ULift.up (p.pullbackSections L U x)) =
      g.app (op (p ⁻¹ᵁ U)) (ULift.up (p.pullbackSections L U x))) : f = g := by
  let M := (Scheme.Modules.pullback p).obj L
  obtain ⟨a, ha⟩ := uliftModulePresheaf_descend (M := M) (N := N) f
  obtain ⟨b, hb⟩ := uliftModulePresheaf_descend (M := M) (N := N) g
  have hab : a = b := by
    apply Scheme.Modules.pullback_hom_ext (g := p) (M := L)
    intro U x
    exact congrArg ULift.down (((ha _ _).symm.trans (h U x)).trans (hb _ _))
  apply PresheafOfModules.hom_ext
  intro V
  ext x
  exact (ha V.unop x.down).trans ((congrArg (fun k : M ⟶ N =>
    ULift.up.{u+1} (k.val.app V x.down)) hab).trans (hb V.unop x.down).symm)

end HodgeAtoms.Stack
