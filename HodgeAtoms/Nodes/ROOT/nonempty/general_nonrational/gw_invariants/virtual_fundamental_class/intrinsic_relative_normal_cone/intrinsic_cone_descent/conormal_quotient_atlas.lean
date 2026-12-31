module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u

abbrev conormalTranslationGrpObjAdapter {U : Scheme.{u}} (V : QuasicoherentSheaf U) :
    GrpObj (((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X) :=
  letI := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).addGrp
  { one := AddMonObj.zero
    mul := AddMonObj.add
    inv := AddGrpObj.neg
    one_mul := AddMonObj.zero_add _
    mul_one := AddMonObj.add_zero _
    mul_assoc := AddMonObj.add_assoc _
    left_inv := AddGrpObj.left_neg _
    right_inv := AddGrpObj.right_neg _ }




end HodgeAtoms.Stack
