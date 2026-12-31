module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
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

theorem bigJFixed_overlap_point
    {T₁ : Scheme.{0}} (d₁ : StackInGroupoids.Hom (schemeStack T₁) D)
    {X₁ : Scheme.{0}} (p₁ : X₁ ⟶ T₁)
    (v₁ : StackInGroupoids.Hom (schemeStack X₁) C)
    (c₁ : Cell(schemeStack X₁,B; v₁.vcomp q,
      (schemeStackMap p₁).vcomp (((schemeStackMap (𝟙 T₁)).vcomp d₁).vcomp a)))
    {f₁ : yoneda.obj X₁ ⟶ (m.family (fib[a,⟨op T₁⟩].obj (fib[d₁,⟨op T₁⟩].obj ⟨⟨𝟙 T₁⟩⟩))).space.left.obj}
    (V₁ : NodeChartRepresentation m a d₁ (𝟙 T₁) p₁ f₁) 
    {T₂ : Scheme.{0}} (d₂ : StackInGroupoids.Hom (schemeStack T₂) D)
    {X₂ : Scheme.{0}} (p₂ : X₂ ⟶ T₂)
    (v₂ : StackInGroupoids.Hom (schemeStack X₂) C)
    (c₂ : Cell(schemeStack X₂,B; v₂.vcomp q,
      (schemeStackMap p₂).vcomp (((schemeStackMap (𝟙 T₂)).vcomp d₂).vcomp a)))
    {f₂ : yoneda.obj X₂ ⟶ (m.family (fib[a,⟨op T₂⟩].obj (fib[d₂,⟨op T₂⟩].obj ⟨⟨𝟙 T₂⟩⟩))).space.left.obj}
    (V₂ : NodeChartRepresentation m a d₂ (𝟙 T₂) p₂ f₂) :
    let b₁ := (schemeStackMap (𝟙 T₁)).vcomp d₁
    let e₁ := Pseudofunctor.StrongTrans.associator (schemeStackMap p₁) b₁ a ≪≫ c₁.symm
    let l₁ := TauCeti.Stack.twoFiberProduct.lift.{1,0} a q ((schemeStackMap p₁).vcomp b₁) v₁ e₁
    let o₁ := TauCeti.Stack.twoFiberProduct.liftCompFst.{1,0} a q ((schemeStackMap p₁).vcomp b₁) v₁ e₁
    V₁.v = l₁ → HEq V₁.cell o₁ →
    let b₂ := (schemeStackMap (𝟙 T₂)).vcomp d₂
    let e₂ := Pseudofunctor.StrongTrans.associator (schemeStackMap p₂) b₂ a ≪≫ c₂.symm
    let l₂ := TauCeti.Stack.twoFiberProduct.lift.{1,0} a q ((schemeStackMap p₂).vcomp b₂) v₂ e₂
    let o₂ := TauCeti.Stack.twoFiberProduct.liftCompFst.{1,0} a q ((schemeStackMap p₂).vcomp b₂) v₂ e₂
    V₂.v = l₂ → HEq V₂.cell o₂ →
    ∀ {S : Scheme.{0}} (x₁ : (schemeStack X₁).toSchPseudofunctor.obj ⟨op S⟩)
      (x₂ : (schemeStack X₂).toSchPseudofunctor.obj ⟨op S⟩)
      (y₁ : (schemeStack T₁).toSchPseudofunctor.obj ⟨op S⟩)
      (y₂ : (schemeStack T₂).toSchPseudofunctor.obj ⟨op S⟩)
      (β₁ : fib[(schemeStackMap p₁).vcomp (schemeStackMap (𝟙 T₁)),⟨op S⟩].obj x₁ ⟶ y₁)
      (β₂ : fib[(schemeStackMap p₂).vcomp (schemeStackMap (𝟙 T₂)),⟨op S⟩].obj x₂ ⟶ y₂)
      (ε : fib[v₁,⟨op S⟩].obj x₁ ⟶ fib[v₂,⟨op S⟩].obj x₂)
      (δ : fib[d₁,⟨op S⟩].obj y₁ ⟶ fib[d₂,⟨op S⟩].obj y₂),
    (cellAt c₁.hom ⟨op S⟩ x₁ ≫ fib[a,⟨op S⟩].map (fib[d₁,⟨op S⟩].map β₁)) ≫ fib[a,⟨op S⟩].map δ =
      fib[q,⟨op S⟩].map ε ≫ cellAt c₂.hom ⟨op S⟩ x₂ ≫ fib[a,⟨op S⟩].map (fib[d₂,⟨op S⟩].map β₂) →
    ∃ F : yoneda.obj S ⟶ (m.family (fib[a,⟨op S⟩].obj (fib[d₁,⟨op S⟩].obj y₁))).space.left.obj,
      F ≫ (m.family (fib[a,⟨op S⟩].obj (fib[d₁,⟨op S⟩].obj y₁))).space.hom.hom = 𝟙 _ ∧
      yoneda.map x₁.down.as ≫ f₁ = F ≫
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
          ((CoGrothendieck.map d₁).map (nodeChartArrow y₁.down.as))) ∧
      yoneda.map x₂.down.as ≫ f₂ = F ≫
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
          ((CoGrothendieck.ι D.toSchPseudofunctor S).map δ ≫
            (CoGrothendieck.map d₂).map (nodeChartArrow y₂.down.as))) := by
  intro b₁ e₁ l₁ o₁ hv₁ ho₁ b₂ e₂ l₂ o₂ hv₂ ho₂ S x₁ x₂ y₁ y₂ β₁ β₂ ε δ h
  let g := cellAt c₁.hom ⟨op S⟩ x₁ ≫ fib[a,⟨op S⟩].map (fib[d₁,⟨op S⟩].map β₁)
  have := B.isGroupoid
  have := C.isGroupoid
  let w : (twoFibreProductStack a q).toSchPseudofunctor.obj ⟨op S⟩ :=
    ⟨fib[d₁,⟨op S⟩].obj y₁, fib[v₁,⟨op S⟩].obj x₁, (asIso g).symm⟩
  have hw := congrArg InducedCategory.Hom.hom ((nodeFamilyPoint m a).1 S w)
  refine ⟨(m.point a S w).hom,hw,?_,?_⟩
  · have ht := bigJFixed_chart_transport m a d₁ p₁ v₁ c₁ V₁ hv₁ ho₁ x₁ (w := w) (𝟙 _) β₁ (𝟙 _) (by
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      rfl)
    rw [CategoryTheory.Functor.map_id, Category.id_comp] at ht
    exact ht
  · refine bigJFixed_chart_transport m a d₂ p₂ v₂ c₂ V₂ hv₂ ho₂ x₂ (w := w) (inv ε) β₂ δ ?_
    change _ ≫ g ≫ _ = _
    rw [show g ≫ _ = _ from h, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
      IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
end HodgeAtoms.Stack
