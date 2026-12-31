module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame

public section

open AlgebraicGeometry CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Transporting a section to the pulled ideal and then applying the
compatible model gives its original conormal coefficient. -/
theorem chartConormalLift_cancel {U P : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i]
    (Y : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
    (mEt : uliftModulePresheaf.{1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U Y)
    (model : uliftModulePresheaf.{1} U.ringCatSheaf.obj i.conormal.obj.val ≅
      schemeEtaleZariskiModulePresheaf U Y) :
    let conormalIso := i.conormalObjIsoPullbackKer.symm
    let conormalLift : uliftModulePresheaf.{1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ⟶
      uliftModulePresheaf.{1} U.ringCatSheaf.obj i.conormal.obj.val :=
      PresheafOfModules.homMk
        (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
          AddCommGrpCat.uliftFunctor.{1, 0})
        (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
    HEq mEt.hom (conormalLift ≫ model.hom) →
    ∀ w : Γ(i.conormal.obj, ⊤),
      mEt.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤ w)) =
        model.hom.app (op ⊤) (ULift.up w) := by
  intro conormalIso conormalLift h w
  rw [eq_of_heq h, PresheafOfModules.comp_app]
  refine congrArg (fun z => model.hom.app (op ⊤) (ULift.up z)) ?_
  exact congrArg (fun a => Scheme.Modules.Hom.app a ⊤ w) i.conormalObjIsoPullbackKer.hom_inv_id

end HodgeAtoms.Stack
