module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model

public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)

/-- The point of an object of the pulled-back curves is its section, transported along the
commutation of the curve model and along the commutation of the 2-fibre product. -/
theorem CurveStackModel.point_eq {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B) (T : Scheme.{0})
    (w : (twoFibreProductStack a q).toSchPseudofunctor.obj ⟨op T⟩) :
    m.point a T w =
      (fib[m.c, ⟨op T⟩].obj
          (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q, ⟨op T⟩].obj w)).val.section_ ≫
        (MarkedCurveSections.familyHom
          ((m.comm.inv.as.app ⟨op T⟩).toNatTrans.app
            (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q, ⟨op T⟩].obj w))).left ≫
        m.familyMap (((twoFibreProductComm a q).inv.as.app ⟨op T⟩).toNatTrans.app w) := by
  rfl

end HodgeAtoms.Stack
