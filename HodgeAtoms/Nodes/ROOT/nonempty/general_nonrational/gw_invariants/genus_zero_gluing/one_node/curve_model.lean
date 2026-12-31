module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_glued
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)

/-- **A stack with a family of curves that classifies marked curves over `ℂ`.** The curves `q : C ⟶ B`
over the stack `B`, with its map `s` to `Spec ℂ`, are described by maps `b` to the stack of all marked
prestable curves and `c` to its universal curve: an object of `B` is a marked curve with a map from its
base to `Spec ℂ`, and an object of `C` is such a curve with a section. -/
structure CurveStackModel (n : ℕ) {B C : StackInGroupoids.{0}} (q : StackInGroupoids.Hom C B)
    (s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))) where
  /-- The marked curve of an object of `B`. -/
  b : B.toSchPseudofunctor ⟶ markedCurveStack.{0} n
  /-- The marked curve and its section of an object of `C`. -/
  c : C.toSchPseudofunctor ⟶ curvePseudofunctor.{0} n
  /-- The curve of an object of `C` is the curve of its image in `B`. -/
  comm : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := C.toSchPseudofunctor)
    (G := markedCurveStack.{0} n)) (Pseudofunctor.StrongTrans.vcomp q b)
    (Pseudofunctor.StrongTrans.vcomp c (projection.{0} n))
  base_equiv : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b,T].prod' fib[s,T]).IsEquivalence
  curve_equiv : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
    (fib[c,T].prod' fib[(Pseudofunctor.StrongTrans.vcomp q s),T]).IsEquivalence

namespace CurveStackModel
variable {n : ℕ} {B C D : StackInGroupoids.{0}} {q : StackInGroupoids.Hom C B}
  {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))} (m : CurveStackModel n q s)

/-- The marked curve of an object of `B`. -/
abbrev family {T : Scheme.{0}} (x : B.toSchPseudofunctor.obj ⟨op T⟩) : MarkedCurveFamily T n :=
  familyOf (fib[m.b,⟨op T⟩].obj x)

/-- The map of curves of an arrow of `B` over a scheme. -/
abbrev familyMap {T : Scheme.{0}} {x y : B.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y) :
    (m.family x).space.left ⟶ (m.family y).space.left :=
  (familyHom (fib[m.b,⟨op T⟩].map f)).left

/-- An object of the curves `C ⟶ B` pulled back along `a : D ⟶ B` is an object of `D` with a point of its
curve. This is the point. -/
def point (a : StackInGroupoids.Hom D B) (T : Scheme.{0})
    (w : (twoFibreProductStack a q).toSchPseudofunctor.obj ⟨op T⟩) :
    AlgSpace.ofScheme.obj T ⟶
      (m.family (fib[a,⟨op T⟩].obj (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} a q),⟨op T⟩].obj w))).space.left :=
  let v := fib[(TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q),⟨op T⟩].obj w
  (fib[m.c,⟨op T⟩].obj v).val.section_ ≫
    (familyHom ((m.comm.inv.as.app ⟨op T⟩).toNatTrans.app v)).left ≫
      m.familyMap (((twoFibreProductComm a q).inv.as.app ⟨op T⟩).toNatTrans.app w)

end CurveStackModel

set_option quotPrecheck false in
/-- The map to `Y` of the stable map `z`. -/
local notation "target(" Y "," n "," β "," z ")" =>
  (CoGrothendieck.fiber ((stableMapFamily Y n β).obj z)).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap Y) ((stableMapFamily Y n β).obj z).base.hom

/-- **The curves in the obstruction theory of the stable maps.** The stack of prestable curves and its
universal curve in the theory `T` classify marked curves over `ℂ`. The map from the stable maps sends a
stable map to its marked curve, and the universal map to `Y` sends a stable map and a point of its curve
to the value of the stable map at this point. -/
structure PrestableTheory.CurveModel {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (T : PrestableTheory Y n β) extends CurveStackModel n T.q T.theory.b where
  /-- The curve that `T` attaches to a stable map is the curve of the stable map. -/
  total : ∀ z : CoGrothendieck (stableMapDMRealization Y n β).X.toSchPseudofunctor,
    (toCurveStackModel.family (fib[T.p,⟨op z.base⟩].obj z.fiber)).space.left.obj ≅
      yoneda.obj ((stableMapCurve Y n β).obj z)
  total_base : ∀ z, (total z).hom ≫ yoneda.map (stableMapCurveBase z) =
    (toCurveStackModel.family (fib[T.p,⟨op z.base⟩].obj z.fiber)).space.hom.hom
  total_mark : ∀ z (j : Fin n),
    ((toCurveStackModel.family (fib[T.p,⟨op z.base⟩].obj z.fiber)).marking j).hom ≫ (total z).hom =
      yoneda.map (stableMapCurveMark j z).1
  total_map : ∀ {z w : CoGrothendieck (stableMapDMRealization Y n β).X.toSchPseudofunctor} (f : z ⟶ w),
    markedCurveTotalMap ((CoGrothendieck.map (Pseudofunctor.StrongTrans.vcomp T.p b)).map f) ≫ (total w).hom =
      (total z).hom ≫ yoneda.map ((stableMapCurve Y n β).map f)
  value : ∀ (S : Scheme.{0}) (w : (twoFibreProductStack T.p T.q).toSchPseudofunctor.obj ⟨op S⟩),
    let z : CoGrothendieck (stableMapDMRealization Y n β).X.toSchPseudofunctor :=
      CoGrothendieck.mk S (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} T.p T.q),⟨op S⟩].obj w)
    yoneda.map (fib[T.theory.F,⟨op S⟩].obj w).down.as =
      (toCurveStackModel.point T.p S w).hom ≫ (total z).hom ≫ yoneda.map target(Y,n,β,z)

end HodgeAtoms.Stack
