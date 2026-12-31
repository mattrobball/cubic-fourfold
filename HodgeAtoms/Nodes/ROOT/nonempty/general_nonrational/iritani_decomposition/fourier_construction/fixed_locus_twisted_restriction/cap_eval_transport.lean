module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public section
open AlgebraicGeometry CategoryTheory Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

/-- A comparison of maps into the evaluation stack transports the marked
point identity through a commuting square of stack maps. -/
theorem bigJFixed_cap_eval_transport {S : Scheme.{0}} {G F X R : StackOver S} {Y : Over S}
    (g : StackOver.Hom G F) (inc : StackOver.Hom G X)
    (p : StackOver.Hom F Rep(Y)) (q : StackOver.Hom X Rep(Y))
    (f : StackOver.Hom F R) (r : StackOver.Hom X R) (h : StackOver.Hom R Rep(Y))
    (sq : @Iso _ Pseudofunctor.StrongTrans.homCategory (g.left.vcomp f.left) (inc.left.vcomp r.left))
    (ep : @Iso _ Pseudofunctor.StrongTrans.homCategory p.left (f.left.vcomp h.left))
    (ev : ∀ V x, (pt(h,V).obj (pt(r,V).obj x)).down.as = (pt(q,V).obj x).down.as) :
    ∀ V x, (pt(p,V).obj (pt(g,V).obj x)).down.as =
      (pt(q,V).obj (pt(inc,V).obj x)).down.as := by
  have eq : g.left.vcomp p.left = inc.left.vcomp (r.left.vcomp h.left) :=
    hom_schemeStack_eq_of_iso
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) g.left ep ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) g.left f.left h.left).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) sq h.left ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) inc.left r.left h.left)
  intro V x
  exact (congrArg (fun u : StackInGroupoids.Hom G.X (schemeStack Y.left) =>
    ((u.app V).toFunctor.obj x).down.as) eq).trans (ev V _)
end HodgeAtoms
