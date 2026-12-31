module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_eval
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
    {T : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D)

theorem bigJFixed_vertical_transport {S : Scheme.{0}}
    {x y : D.toSchPseudofunctor.obj ⟨op S⟩} (δ : x ⟶ y)
    {Z : CoGrothendieck D.toSchPseudofunctor} (u : CoGrothendieck.mk S y ⟶ Z) :
    HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
      ((CoGrothendieck.ι D.toSchPseudofunctor S).map δ ≫ u)) =
    (m.familyMap (fib[a,⟨op S⟩].map δ)).hom ≫
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map u) := by
  rw [CategoryTheory.Functor.map_comp, HodgeAtoms.markedCurveTotalMap_comp,
    coGrothendieck_map_ι_map, HodgeAtoms.markedCurveTotalMap_ι]
  rfl

theorem bigJFixed_chart_transport {X : Scheme.{0}} (p : X ⟶ T)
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
      (m.point a S w).hom ≫
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
          ((CoGrothendieck.ι D.toSchPseudofunctor S).map δ ≫
            (CoGrothendieck.map d).map (nodeChartArrow y.down.as))) := by
  intro b e l o hv ho S x y w α β δ h
  refine (bigJFixed_chart_eval m a d p v c V hv ho x (w := w) α β δ h).trans ?_
  exact congrArg ((m.point a S w).hom ≫ ·)
    (bigJFixed_vertical_transport m a δ ((CoGrothendieck.map d).map (nodeChartArrow y.down.as))).symm
end HodgeAtoms.Stack
