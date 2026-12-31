module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionClauseGeneric

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- The comparison of the multiplication proof on `quotientCompare`. -/
private lemma scalarIsoT_hom_heq_compare (T : Over X) (r : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩) :
    HEq (S.scalarIsoT T.left r T.hom x).hom ((S.quotientCompare T r).hom.app x) :=
  (S.scalarIsoT_hom_heq T.left r T.hom x).trans (S.quotientCompare_hom_heq T r x).symm

/-- The multiplication comparison of `quotientAction` is that of scalar pushforward. -/
lemma quotientAction_assocIso_app (T : Over X) (r t : Γ(T.left, ⊤)) (x : S.Q.obj ⟨op T⟩) :
    (S.quotientAction.assocIso T.left r t).hom.app ((S.fibFunctor T).obj x) ≫
        (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T.left r ⋙
      (S.quotientAction.action.app ⟨op T.left⟩).toFunctor).map ((S.quotientCompare T t).hom.app x) ≫
        (S.quotientCompare T r).hom.app ((S.scaleQ T t).obj x) =
      (S.quotientCompare T (r * t)).hom.app x ≫
        (S.fibFunctor T).map ((S.scaleQMulIso T r t).hom.app x) :=
  mul_move (S.quotientAssocIso_hom_app_mk_eq T.left r t T.hom x)
    (C' := S.Q.obj ⟨op T⟩) (iC' := (S.Q.obj ⟨op T⟩).str) rfl HEq.rfl
    (F' := S.fibFunctor T) (heq_of_eq (S.fibT_eq T.left T.hom))
    (S.quotientAction_scalarAction T.left r) (S.quotientAction_scalarAction T.left t)
    (S.quotientAction_scalarAction T.left (r * t))
    (P' := S.scaleQ T (r * t)) (Qt' := S.scaleQ T t) (Qr' := S.scaleQ T r)
    HEq.rfl HEq.rfl HEq.rfl (β' := S.scaleQMulIso T r t) HEq.rfl
    (α' := S.quotientAction.assocIso T.left r t) (S.assocIso_heq T.left r t).symm
    (x' := x) HEq.rfl
    (C₃ := S.quotientCompare T (r * t)) (S.scalarIsoT_hom_heq_compare T (r * t) x)
    (Ct := S.quotientCompare T t) (S.scalarIsoT_hom_heq_compare T t x)
    (Cr := S.quotientCompare T r)
    (S.scalarIsoT_hom_heq_compare T r ((S.scaleQ T t).obj x))

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
