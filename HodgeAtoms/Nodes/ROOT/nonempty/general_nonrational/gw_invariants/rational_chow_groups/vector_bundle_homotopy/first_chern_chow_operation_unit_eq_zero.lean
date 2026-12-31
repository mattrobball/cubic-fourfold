module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.tensor_additivity
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iso
import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.PerfectnessAlongADenseSubsite
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The first Chern operation of the unit sheaf of modules on the small étale site is zero:
`c₁(𝒪_Y) ∩ - = 0` on every rational Chow group. -/
@[blueprint "first_chern_chow_operation_unit_eq_zero"]
theorem firstChernChowOperation_unit_eq_zero
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    [TauCeti.SheafOfModules.IsInvertible (R := structureSheaf Y.X.toSchPseudofunctor)
      (SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor))]
    (m : ℤ) (γ : rationalChowGroup Y.X m) :
    firstChernChowOperation Y hY
      (SheafOfModules.unit (structureSheaf Y.X.toSchPseudofunctor)) m γ = 0 := by
  let R := structureSheaf Y.X.toSchPseudofunctor
  let Rc := structureSheafCommRing Y.X.toSchPseudofunctor
  let e := structureSheafComparison Y.X
  let toComm := SheafOfModules.restrictScalars.{u + 1} e.hom
  let fromComm := SheafOfModules.restrictScalars.{u + 1} e.inv
  let U : SheafOfModules.{u + 1} R := SheafOfModules.unit R
  let Uc : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf Rc) :=
    SheafOfModules.unit _
  let LM : SheafOfModules.{u + 1} R :=
    fromComm.obj (TauCeti.SheafOfModules.tensorProduct Rc (toComm.obj U) (toComm.obj U))
  have ha1 : toComm.obj U ≅ Uc :=
    Stacks.AlgebraicGeometry.RingedSite.restrictScalarsUnitIsoOfIso e
  have ha3 : fromComm.obj Uc ≅ U :=
    Stacks.AlgebraicGeometry.RingedSite.restrictScalarsUnitIsoOfIso e.symm
  have htens : TauCeti.SheafOfModules.tensorProduct Rc (toComm.obj U) (toComm.obj U) ≅ Uc :=
    (TauCeti.SheafOfModules.tensorProductCongrLeft Rc ha1).trans
      ((TauCeti.SheafOfModules.tensorProductCongrRight Rc ha1).trans
        (TauCeti.SheafOfModules.tensorProductUnitIsoLeft Rc Uc))
  have eLM : LM ≅ U := (fromComm.mapIso htens).trans ha3
  letI : TauCeti.SheafOfModules.IsInvertible (R := R) LM :=
    TauCeti.SheafOfModules.IsInvertible.of_iso (M := U) (N := LM) eLM.symm
  have hadd : firstChernChowOperation Y hY LM m =
      firstChernChowOperation Y hY U m + firstChernChowOperation Y hY U m :=
    firstChernChowOperation_tensor_additivity Y hY U U m
  have hiso : firstChernChowOperation Y hY LM m = firstChernChowOperation Y hY U m :=
    firstChernChowOperation_iso Y hY LM U eLM m
  have h1 := LinearMap.congr_fun hadd γ
  have h2 := LinearMap.congr_fun hiso γ
  rw [LinearMap.add_apply, h2] at h1
  exact add_eq_left.mp h1.symm

end HodgeAtoms.Stack
