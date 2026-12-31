module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.model_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map_helpers
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- A prestable marking remains the same marking for every lift whose second
projection is isomorphic to that section. -/
theorem bigJFixed_prestable_section {n : ℕ} {B C : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {d : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q d) (i : Fin n) :
    ∃ (r : StackInGroupoids.Hom B C)
      (_b : Cell(B,B; Pseudofunctor.StrongTrans.id B.toSchPseudofunctor,r.vcomp q)),
    ∀ {D : StackInGroupoids.{0}} (p : StackInGroupoids.Hom D B)
      (S : Scheme.{0}) (x : (twoFibreProductStack p q).toSchPseudofunctor.obj ⟨op S⟩)
      (z : B.toSchPseudofunctor.obj ⟨op S⟩),
      (x.snd ⟶ fib[r,⟨op S⟩].obj z) →
      m.point p S x = (m.family (fib[p,⟨op S⟩].obj x.fst)).marking i := by
  let a : StackInGroupoids.Hom B B := Pseudofunctor.StrongTrans.id _
  obtain ⟨l,c,hm⟩ := nodeFamilySection m a (K := B) a
    (fun z => (m.family z.fiber).marking i)
    (fun z => MarkedCurveFamily.marking_comp_hom _ _) (fun {z w} f => by
      have h := markedCurveTotalMap_marking ((CoGrothendieck.map (a.vcomp m.b)).map
        ((CoGrothendieck.map a).map f)) i
      rw [Stack.markedCurveTotalMap_def] at h
      exact h)
  let π := TauCeti.Stack.twoFiberProduct.fst.{1,0} a q
  let ρ := TauCeti.Stack.twoFiberProduct.snd.{1,0} a q
  let r := l.vcomp ρ
  let b : Cell(B,B;a,r.vcomp q) := c ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (l.vcomp π)).symm ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) l π a ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) l (twoFibreProductComm a q) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) l ρ q).symm
  refine ⟨r,b,?_⟩
  intro D p S x z f
  let V := LocallyDiscrete.mk (op S)
  have test {W : StackInGroupoids.{0}} (g : StackInGroupoids.Hom W B)
      (y : (twoFibreProductStack g q).toSchPseudofunctor.obj V) :
      m.point g S y = (m.family (fib[g,V].obj y.fst)).marking i ↔
      (fib[m.c,V].obj y.snd).val.section_ = (familyOf (fib[m.c,V].obj y.snd).obj).marking i := by
    rw [m.point_eq]
    erw [← Category.assoc]
    exact (bigJFixed_mark_plain (fib[m.b,V].map
      (((twoFibreProductComm g q).inv.as.app V).toNatTrans.app y)) _ i).trans
      (bigJFixed_mark_plain ((m.comm.inv.as.app V).toNatTrans.app y.snd) _ i)
  apply (test p x).mpr
  let u := fib[m.c,V].map f
  apply (bigJFixed_mark_plain u.hom _ i).mp
  have hv : (fib[m.c,V].obj x.snd).val.section_ ≫ (familyHom u.hom).left =
      (fib[m.c,V].obj (fib[r,V].obj z)).val.section_ :=
    congrArg (fun e : SplitEpi (familyOf (fib[m.c,V].obj (fib[r,V].obj z)).obj).space.hom =>
      e.section_) u.map_val
  exact hv.trans ((test a (fib[l,V].obj z)).mp
    ((bigJFixed_mark_plain (fib[m.b,V].map (fib[a,V].map
      ((c.inv.as.app V).toNatTrans.app z))) _ i).mp (hm S z)))
end HodgeAtoms.Stack
