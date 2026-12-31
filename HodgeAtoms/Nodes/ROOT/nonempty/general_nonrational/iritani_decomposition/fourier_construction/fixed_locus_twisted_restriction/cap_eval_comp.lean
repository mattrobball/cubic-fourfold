module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_eval_transport
public section
open AlgebraicGeometry CategoryTheory Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

/-- Compare evaluations across the split square while keeping the
forgetful map on the same side of the composition as in ordered gluing. -/
theorem bigJFixed_cap_eval_comp {S : Scheme.{0}} {G F X R M : StackOver S} {Y : Over S}
    (g : StackOver.Hom G F) (inc : StackOver.Hom G X)
    (f : StackOver.Hom F R) (r : StackOver.Hom X R)
    (v : StackOver.Hom R M) (h : StackOver.Hom M Rep(Y)) (q : StackOver.Hom X Rep(Y))
    (sq : @Iso _ Pseudofunctor.StrongTrans.homCategory (g.left.vcomp f.left) (inc.left.vcomp r.left))
    (ev : ∀ V x, (pt(h,V).obj (pt(r ≫ v,V).obj x)).down.as = (pt(q,V).obj x).down.as) :
    ∀ V x, (pt(f ≫ v ≫ h,V).obj (pt(g,V).obj x)).down.as =
      (pt(q,V).obj (pt(inc,V).obj x)).down.as := by
  let t : StackOver.Hom R Rep(Y) := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ v h
  let p : StackOver.Hom F Rep(Y) := @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ f t
  exact bigJFixed_cap_eval_transport g inc p q f r t sq (Iso.refl _) ev

end HodgeAtoms
