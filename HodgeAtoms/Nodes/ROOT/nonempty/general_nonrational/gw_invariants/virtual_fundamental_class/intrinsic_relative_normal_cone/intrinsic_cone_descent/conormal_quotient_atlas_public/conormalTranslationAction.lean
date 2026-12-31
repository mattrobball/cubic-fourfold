module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Triangulated.Subcategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u


abbrev conormalTranslationAction {U : Scheme.{u}} {I V : QuasicoherentSheaf U} (d : I ⟶ V) :
    let G := (relativeSpecSymmetricAlgebraAddGrp U).obj (op V)
    let C := (relativeSpecSymmetricAlgebraAddGrp U).obj (op I)
    letI := conormalTranslationGrpObjAdapter V
    ModObj G.X C.X :=
  let A := relativeSpecSymmetricAlgebraAddGrp U
  let G := A.obj (op V)
  let C := A.obj (op I)
  let δ := (A.map d.op).hom.hom
  letI := G.addGrp
  letI := C.addGrp
  letI := conormalTranslationGrpObjAdapter V
  letI : IsAddMonHom δ := isAddMonHom_relativeSpec_map d
  letI := AddModObj.regular C.X
  letI := AddMod.scalarRestriction δ C.X
  { smul := AddModObj.vadd
    one_smul := AddModObj.zero_vadd _
    mul_smul := AddModObj.add_vadd _ }



end HodgeAtoms.Stack
