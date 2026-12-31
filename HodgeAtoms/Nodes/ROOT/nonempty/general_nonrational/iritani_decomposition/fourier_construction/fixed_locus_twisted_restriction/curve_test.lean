module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_cancel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_iso
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.squares
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "h[" T "]" => schemeStack T
local notation "π(" a "," q ")" => pulledCurves a q
variable {n : ℕ} {B C D : StackInGroupoids.{0}} {q : StackInGroupoids.Hom C B}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {T : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D)

/-- A Cartesian scheme chart of the universal curve over a test of the gluing
base is the marked curve of that test, with the given comparison on points. -/
theorem bigJFixed_curve_test {X : Scheme.{0}} (p : X ⟶ T)
    (v : StackInGroupoids.Hom (schemeStack X) C)
    (c : Cell(schemeStack X,B; v.vcomp q,
      (schemeStackMap p).vcomp (((schemeStackMap (𝟙 T)).vcomp d).vcomp a)))
    (h : IsTwoCartesianWithCell (F := C) (X := B) (F' := schemeStack X) (X' := schemeStack T)
      q (((schemeStackMap (𝟙 T)).vcomp d).vcomp a) v (schemeStackMap p) c) :
    let b := (schemeStackMap (𝟙 T)).vcomp d
    let e := Pseudofunctor.StrongTrans.associator (schemeStackMap p) b a ≪≫ c.symm
    let l := TauCeti.Stack.twoFiberProduct.lift.{1,0} a q ((schemeStackMap p).vcomp b) v e
    let o := TauCeti.Stack.twoFiberProduct.liftCompFst.{1,0} a q ((schemeStackMap p).vcomp b) v e
    ∃ f : yoneda.obj X ≅ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj,
      f.hom ≫ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.hom.hom =
        yoneda.map p ∧
      ∃ V : NodeChartRepresentation m a d (𝟙 T) p f.hom, V.v = l ∧ HEq V.cell o := by
  intro b e l o
  have hc := bigJFixed_test_cancel h e (by
    intro V x
    change cellAt (c ≪≫ (Pseudofunctor.StrongTrans.associator (schemeStackMap p) b a).symm).hom V x = _
    rw [DmSquare.cellAt_trans_hom, Iso.symm_hom, DmSquare.cellAt_associator_inv]
    exact Category.comp_id _)
  obtain ⟨f,hf,hval⟩ := bigJFixed_test_value m a d (𝟙 T) p l o hc
  rw [Category.comp_id] at hf
  let V : NodeChartRepresentation m a d (𝟙 T) p f := ⟨l,o,hc,hval⟩
  let _ := bigJFixed_test_iso m a d V hf
  exact ⟨asIso f,hf,V,rfl,HEq.rfl⟩
end HodgeAtoms.Stack
