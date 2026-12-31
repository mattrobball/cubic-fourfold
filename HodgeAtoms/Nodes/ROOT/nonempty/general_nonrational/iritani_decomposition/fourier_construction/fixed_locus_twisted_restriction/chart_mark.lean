module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.node_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow.api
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
theorem bigJFixed_chart_mark {n₁ n₂ k : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    {e : OneNodeMarks i₁ i₂ ≃ Fin k} {B C B₁ C₁ B₂ C₂ D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {q₁ : StackInGroupoids.Hom C₁ B₁} {q₂ : StackInGroupoids.Hom C₂ B₂}
    {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {s₁ : StackInGroupoids.Hom B₁ (schemeStack (Spec (.of ℂ)))}
    {s₂ : StackInGroupoids.Hom B₂ (schemeStack (Spec (.of ℂ)))}
    {m : CurveStackModel k q s} {m₁ : CurveStackModel n₁ q₁ s₁} {m₂ : CurveStackModel n₂ q₂ s₂}
    {γ : StackInGroupoids.Hom D B} {a₁ : StackInGroupoids.Hom D B₁} {a₂ : StackInGroupoids.Hom D B₂}
    (N : OneNodeFamily (pulledCurves γ q) (pulledCurves a₁ q₁) (pulledCurves a₂ q₂))
    (H : OneNodeCurveCutGluing (F := D.toSchPseudofunctor) i₁ i₂ e
      (Pseudofunctor.StrongTrans.vcomp a₁ m₁.b) (Pseudofunctor.StrongTrans.vcomp a₂ m₂.b)
      (Pseudofunctor.StrongTrans.vcomp γ m.b))
    (gl : N.IsGluingOf (m := m) (m₁ := m₁) (m₂ := m₂) H)
    {T : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D)
    {X : Scheme.{0}} (p : X ⟶ T)
    (v : StackInGroupoids.Hom (schemeStack X) C)
    (c : Cell(schemeStack X,B; v.vcomp q,
      (schemeStackMap p).vcomp (((schemeStackMap (𝟙 T)).vcomp d).vcomp γ)))
    {f : yoneda.obj X ⟶ (m.family (fib[γ,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj}
    (V : NodeChartRepresentation m γ d (𝟙 T) p f) :
    let b := (schemeStackMap (𝟙 T)).vcomp d
    let e := Pseudofunctor.StrongTrans.associator (schemeStackMap p) b γ ≪≫ c.symm
    let l := TauCeti.Stack.twoFiberProduct.lift.{1,0} γ q ((schemeStackMap p).vcomp b) v e
    let o := TauCeti.Stack.twoFiberProduct.liftCompFst.{1,0} γ q ((schemeStackMap p).vcomp b) v e
    V.v = l → HEq V.cell o →
    let t := fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩
    let z := fib[N.s,⟨op T⟩].obj t
    let w := fib[N.l,⟨op T⟩].obj z
    let θ := (N.overL.inv.as.app ⟨op T⟩).toNatTrans.app z ≫
      (N.sectionL.inv.as.app ⟨op T⟩).toNatTrans.app t
    ∀ (x : (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩)
      (α : fib[v,⟨op T⟩].obj x ⟶ w.snd)
      (β : fib[(schemeStackMap p).vcomp (schemeStackMap (𝟙 T)),⟨op T⟩].obj x ⟶ ⟨⟨𝟙 T⟩⟩),
      fib[q,⟨op T⟩].map α ≫ w.iso.inv ≫ fib[γ,⟨op T⟩].map θ =
        cellAt c.hom ⟨op T⟩ x ≫ fib[γ,⟨op T⟩].map (fib[d,⟨op T⟩].map β) →
    yoneda.map x.down.as ≫ f =
      ((m₁.family (fib[a₁,⟨op T⟩].obj t)).marking i₁).hom ≫
        (H.glue (CoGrothendieck.mk T t)).left.left.hom := by
  intro b e' l o hv ho t z w θ x α β h
  have he : nodeChartArrow (𝟙 T) = 𝟙 _ := by
    have : CategoryTheory.IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨op T⟩) := by
      rw [schemeStack_toSchPseudofunctor]
      infer_instance
    exact CoGrothendieck.Hom.ext _ _ (nodeChartArrow_base _) (Subsingleton.elim _ _)
  have ht := bigJFixed_chart_eval m γ d p v c V hv ho x (y := ⟨⟨𝟙 T⟩⟩) (w := w) α β θ h
  refine ht.trans ?_
  dsimp only [θ]
  erw [he, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    HodgeAtoms.markedCurveTotalMap_id, Category.comp_id, nodeFamilyMapComp, ← Category.assoc]
  exact congrArg InducedCategory.Hom.hom (bigJFixed_node_mark N H gl T t)
end HodgeAtoms.Stack
