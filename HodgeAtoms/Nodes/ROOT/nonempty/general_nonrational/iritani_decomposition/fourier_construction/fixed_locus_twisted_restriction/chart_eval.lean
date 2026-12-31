module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_point
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete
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

theorem bigJFixed_chart_eval {X : Scheme.{0}} (p : X ⟶ T)
    (v : StackInGroupoids.Hom (schemeStack X) C)
    (c : Cell(schemeStack X,B; v.vcomp q,
      (schemeStackMap p).vcomp (((schemeStackMap (𝟙 T)).vcomp d).vcomp a)))
    {f : yoneda.obj X ⟶ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj}
    (V : NodeChartRepresentation m a d (𝟙 T) p f) :
    let b := (schemeStackMap (𝟙 T)).vcomp d
    let e := Pseudofunctor.StrongTrans.associator (schemeStackMap p) b a ≪≫ c.symm
    let l := TauCeti.Stack.twoFiberProduct.lift.{1,0} a q ((schemeStackMap p).vcomp b) v e
    let o := TauCeti.Stack.twoFiberProduct.liftCompFst.{1,0} a q ((schemeStackMap p).vcomp b) v e
    V.v = l → HEq V.cell o →
    ∀ {S : Scheme.{0}} (x : (schemeStack X).toSchPseudofunctor.obj ⟨op S⟩)
      {y : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩}
      {w : (twoFibreProductStack a q).toSchPseudofunctor.obj ⟨op S⟩}
      (α : fib[v,⟨op S⟩].obj x ⟶ w.snd)
      (β : fib[(schemeStackMap p).vcomp (schemeStackMap (𝟙 T)),⟨op S⟩].obj x ⟶ y)
      (δ : w.fst ⟶ fib[d,⟨op S⟩].obj y),
      fib[q,⟨op S⟩].map α ≫ w.iso.inv ≫ fib[a,⟨op S⟩].map δ =
        cellAt c.hom ⟨op S⟩ x ≫ fib[a,⟨op S⟩].map (fib[d,⟨op S⟩].map β) →
    yoneda.map x.down.as ≫ f =
      (m.point a S w).hom ≫ (m.familyMap (fib[a,⟨op S⟩].map δ)).hom ≫
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
          ((CoGrothendieck.map d).map (nodeChartArrow y.down.as))) := by
  intro b e l o hv ho S x y w α β δ h
  have : CategoryTheory.IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨op S⟩) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  have he := IsDiscrete.eq_of_hom β
  subst y
  refine bigJFixed_chart_point m a d p v c V hv ho x (w := w) α (𝟙 _) δ ?_
  refine h.trans (congrArg (cellAt c.hom ⟨op S⟩ x ≫ ·)
    (congrArg (fib[a,⟨op S⟩].map) (congrArg (fib[d,⟨op S⟩].map) ?_)))
  exact Subsingleton.elim _ _
end HodgeAtoms.Stack
