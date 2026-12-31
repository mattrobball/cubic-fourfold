module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.conormalTranslationAction

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u



/-- The quotient of the dual of I by the dual of V, acting through the dual of d. -/
def conormalTranslationQuotient {U : Scheme.{u}} {I V : QuasicoherentSheaf U}
    (d : I ⟶ V) : StackOver U :=
  let G := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op V)).X
  let C := ((relativeSpecSymmetricAlgebraAddGrp U).obj (op I)).X
  letI := conormalTranslationGrpObjAdapter V
  letI := conormalTranslationAction d
  letI : IsAffineHom G.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj V))).prop
  quotientStackOver G C


end HodgeAtoms.Stack
