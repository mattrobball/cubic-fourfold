module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_tensor_power

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- In frames of two line modules, their tensor has the product coordinate. -/
@[blueprint "binary_tensor_frame_smul"]
theorem exists_binary_tensorFrame
    (X : StackInGroupoids.{u})
    (A B : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (eA : SheafOfModules.unit ((TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)).over U) ≅ A.over U)
    (eB : SheafOfModules.unit ((TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)).over U) ≅ B.over U) :
    let R := structureSheaf X.toSchPseudofunctor
    let Rc := structureSheafCommRing X.toSchPseudofunctor
    let res := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv
    let P := TauCeti.SheafOfModules.tensorProduct Rc A B
    ∃ (dA : SheafOfModules.unit (R.over U) ≅ (res.obj A).over U)
      (dB : SheafOfModules.unit (R.over U) ≅ (res.obj B).over U)
      (dP : SheafOfModules.unit (R.over U) ≅ (res.obj P).over U),
      (∀ V : (Over U)ᵒᵖ,
        dA.hom.val.app V (1 : (R.over U).obj.obj V) =
          eA.hom.val.app V (1 : (Rc.over U).obj.obj V)) ∧
      (∀ V : (Over U)ᵒᵖ,
        dB.hom.val.app V (1 : (R.over U).obj.obj V) =
          eB.hom.val.app V (1 : (Rc.over U).obj.obj V)) ∧
      ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (i : V ⟶ U)
        (r s : R.obj.obj (op V)),
        (r * s) • (show (res.obj P).val.obj (op V) from
          dP.hom.val.app (op (Over.mk i)) (1 : R.obj.obj (op V))) =
        tensorSectionValue Rc A B (op V)
          (show A.val.obj (op V) from r • (show (res.obj A).val.obj (op V) from
            dA.hom.val.app (op (Over.mk i)) (1 : R.obj.obj (op V))))
          (show B.val.obj (op V) from s • (show (res.obj B).val.obj (op V) from
            dB.hom.val.app (op (Over.mk i)) (1 : R.obj.obj (op V)))) := by
  intro R Rc res P
  let S := TauCeti.SheafOfModules.ringCatSheaf Rc
  let f : S ≅ R := structureSheafComparison X
  obtain ⟨eP, heP⟩ := tensorSectionValue_frame_of_frames Rc A B U eA eB
  obtain ⟨dA, hdA⟩ := restrictFrame_one f.inv A U eA
  obtain ⟨dB, hdB⟩ := restrictFrame_one f.inv B U eB
  obtain ⟨dP, hdP⟩ := restrictFrame_one f.inv P U eP
  refine ⟨dA, dB, dP, hdA, hdB, ?_⟩
  intro V i r s
  let T := op (Over.mk i)
  let a : A.val.obj (op V) := eA.hom.val.app T (1 : S.obj.obj (op V))
  let b : B.val.obj (op V) := eB.hom.val.app T (1 : S.obj.obj (op V))
  let p : P.val.obj (op V) := eP.hom.val.app T (1 : S.obj.obj (op V))
  let c : S.obj.obj (op V) := f.inv.hom.app (op V) r
  let d : S.obj.obj (op V) := f.inv.hom.app (op V) s
  have hA : (show A.val.obj (op V) from r • (show (res.obj A).val.obj (op V) from
      dA.hom.val.app T (1 : R.obj.obj (op V)))) = c • a := by
    change c • (show A.val.obj (op V) from dA.hom.val.app T (1 : R.obj.obj (op V))) = c • a
    exact congrArg (fun x : A.val.obj (op V) => c • x) (hdA T)
  have hB : (show B.val.obj (op V) from s • (show (res.obj B).val.obj (op V) from
      dB.hom.val.app T (1 : R.obj.obj (op V)))) = d • b := by
    change d • (show B.val.obj (op V) from dB.hom.val.app T (1 : R.obj.obj (op V))) = d • b
    exact congrArg (fun x : B.val.obj (op V) => d • x) (hdB T)
  have hP : (show P.val.obj (op V) from (r * s) •
      (show (res.obj P).val.obj (op V) from dP.hom.val.app T (1 : R.obj.obj (op V)))) =
      (c * d) • p := by
    change f.inv.hom.app (op V) (r * s) •
      (show P.val.obj (op V) from dP.hom.val.app T (1 : R.obj.obj (op V))) = (c * d) • p
    rw [map_mul]
    exact congrArg (fun x : P.val.obj (op V) => (c * d) • x) (hdP T)
  have hframe : p = tensorSectionValue Rc A B (op V) a b := heP V i
  calc
    _ = (c * d) • p := hP
    _ = (c * d) • tensorSectionValue Rc A B (op V) a b := congrArg ((c * d) • ·) hframe
    _ = tensorSectionValue Rc A B (op V) (c • a) (d • b) :=
      (tensorSectionValue_smul_smul Rc A B (op V) c d a b).symm
    _ = _ := congrArg₂ (tensorSectionValue Rc A B (op V)) hA.symm hB.symm

end HodgeAtoms.Stack
