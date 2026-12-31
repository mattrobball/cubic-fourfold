module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientPointModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTotal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u







universe v


set_option backward.isDefEq.respectTransparency false in
def conormalQuotientPointModel {U : Scheme.{schemeLevel}} {E H : QuasicoherentSheaf U} (d : E ⟶ H)
    {D : Type u} [Category.{v} D] {J : GrothendieckTopology D}
    (f : Arrow (Sheaf J AddCommGrpCat.{max schemeLevel sheafLevel})) (tests : D ⥤ Over U)
    (Q : (conormalTranslationQuotient d).X.toSchPseudofunctor.CoGrothendieck ⥤
      (abelianQuotientStack J f.left f.right f.hom).CoGrothendieck) : Type _ :=
  let A := relativeSpecSymmetricAlgebraAddGrp U
  letI := conormalTranslationGrpObjAdapter H
  letI := conormalTranslationAction d
  NormalQuotientPointModel (A.map d.op).hom.hom f.hom tests (conormalQuotientTotal d) Q










end HodgeAtoms.Stack

