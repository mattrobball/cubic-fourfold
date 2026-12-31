module

public import TauCeti.AlgebraicGeometry.RelativeSpec.SymmetricAlgebra.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.NormalQuotientScalarPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTotal

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe schemeLevel sheafLevel u







universe v



set_option backward.isDefEq.respectTransparency false in
def conormalQuotientScalarModel {B U : Scheme.{schemeLevel}} {E H : QuasicoherentSheaf U}
    (d : E ⟶ H)
    {p : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor}
    (act : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U)
      (conormalTranslationQuotient d).X (conormalTranslationQuotient d).toBase p) : Type _ :=
  let A := relativeSpecSymmetricAlgebraAddGrp U
  letI := conormalTranslationGrpObjAdapter H
  letI := conormalTranslationAction d
  letI : IsAffineHom (A.obj (op H)).X.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  let scale (F : QuasicoherentSheaf U) (T : Over U) (s : Γ(T.left, ⊤))
      (x : T ⟶ (A.obj (op F)).X) : T ⟶ (A.obj (op F)).X :=
    CartesianMonoidalCategory.lift ((AffineSpace.homAsOverEquiv T).symm (fun _ => s)) x ≫
      relativeSpecSymmetricAlgebraSMul F
  NormalQuotientScalarPushforward act (conormalQuotientTotal d) (scale H) (scale E)









end HodgeAtoms.Stack

