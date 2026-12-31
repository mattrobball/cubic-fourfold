module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Subcategory

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TopologicalSpace
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- On each lifted open, the scalar action on the lifted native pushforward module is the
universe lift of the corresponding native scalar action over the inverse-image open. -/
@[blueprint "zariski_lifted_module_direct_image_target_sectionwise_smul"]
theorem zariskiLiftedModuleDirectImage_target_sectionwise_smul
    {X S : Scheme.{u}} (f : X ⟶ S) :
    ∀ (M : X.Modules) (U : (AsSmall.{u+1} S.Opens)ᵒᵖ)
      (r : (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} S).1).obj.obj U)
      (x : ((Scheme.Modules.pushforward f ⋙ nativeZariskiSheafLift S).obj M).val.obj U),
      ((((Scheme.Modules.pushforward f ⋙ nativeZariskiSheafLift S).obj M).val.obj U).smul r).asHom x =
        ULift.up
          (((((Scheme.Modules.pushforward f).obj M).val.obj
            (Opposite.op (AsSmall.down.obj U.unop))).smul
              ((r : ULift.{u+1} ((S.ringCatSheaf.obj.obj (Opposite.op
                (AsSmall.down.obj U.unop))) : Type u)).down)).asHom
            ((x : ULift.{u+1} ((((Scheme.Modules.pushforward f).obj M).val.obj
              (Opposite.op (AsSmall.down.obj U.unop))) : Type u)).down)) := by
  intro M U r x
  rfl

end HodgeAtoms.SchemeEtaleZariski
