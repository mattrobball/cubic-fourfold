module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_maps

public section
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
local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q

theorem nodePointVertical {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    (S : Scheme.{0}) {x y : pull(a,q).toSchPseudofunctor.obj ⟨op S⟩} (l : x ⟶ y) :
    m.point a S x ≫ m.familyMap (fib[a,⟨op S⟩].map (fib[π(a,q),⟨op S⟩].map l)) = m.point a S y := by
  have hnat := (nodeFamilyPoint m a).2 ((CoGrothendieck.ι _ S).map l)
  rw [coGrothendieck_map_ι_map, coGrothendieck_map_ι_map, HodgeAtoms.markedCurveTotalMap_ι,
    CoGrothendieck.ι_map_base] at hnat
  apply InducedCategory.hom_ext
  exact hnat.trans ((congrArg (· ≫ (m.point a S y).hom) (yoneda.map_id S)).trans (Category.id_comp _))

theorem nodeChartRepresent {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {T U X : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D)
    (u : U ⟶ T) (p : X ⟶ U)
    (f : yoneda.obj X ⟶ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj)
    (h : IsPullback f (yoneda.map p)
      (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.hom.hom (yoneda.map u)) :
    Nonempty (NodeChartRepresentation m a d u p f) := by
  let t := (schemeStackMap u).vcomp d
  let P := π(a,q)
  obtain ⟨r,hr,hn,he⟩ := nodeChartSections m a d u p f h.w
  obtain ⟨v,o,ho⟩ := nodeFamilySection m a ((schemeStackMap p).vcomp t) r hr hn
  let V (S : Scheme.{0}) (w : pull(a,q).toSchPseudofunctor.obj ⟨op S⟩)
      (b : S ⟶ U) (θ : fib[P,⟨op S⟩].obj w ⟶ fib[t,⟨op S⟩].obj ⟨⟨b⟩⟩) :=
    m.point a S w ≫ m.familyMap (fib[a,⟨op S⟩].map θ)
  let J {S : Scheme.{0}} (b : S ⟶ U) :=
    (CoGrothendieck.map (a.vcomp m.b)).map ((CoGrothendieck.map d).map (nodeChartArrow (b ≫ u)))
  let E (S : Scheme.{0}) (w : pull(a,q).toSchPseudofunctor.obj ⟨op S⟩)
      (b : S ⟶ U) (θ : fib[P,⟨op S⟩].obj w ⟶ fib[t,⟨op S⟩].obj ⟨⟨b⟩⟩) :=
    (V S w b θ).hom ≫ HodgeAtoms.markedCurveTotalMap (J b)
  have ev (S : Scheme.{0}) (k : S ⟶ X) :
      E S (fib[v,⟨op S⟩].obj ⟨⟨k⟩⟩) (k ≫ p) (cellAt o.inv ⟨op S⟩ ⟨⟨k⟩⟩) = yoneda.map k ≫ f := by
    unfold E V
    erw [ho]
    exact he S k
  refine ⟨⟨v,o.symm,?_,fun S k => ?_⟩⟩
  case refine_2 =>
    exact (Category.assoc _ _ _).symm.trans (ev S k)
  have base (S : Scheme.{0}) (w : pull(a,q).toSchPseudofunctor.obj ⟨op S⟩) (b : S ⟶ U)
      (θ : fib[P,⟨op S⟩].obj w ⟶ fib[t,⟨op S⟩].obj ⟨⟨b⟩⟩) :
      V S w b θ ≫ (m.family (fib[a,⟨op S⟩].obj (fib[t,⟨op S⟩].obj ⟨⟨b⟩⟩))).space.hom = 𝟙 _ := by
    unfold V CurveStackModel.familyMap
    rw [Category.assoc, Over.w]
    exact (nodeFamilyPoint m a).1 S w
  have L (S : Scheme.{0}) (w w' : pull(a,q).toSchPseudofunctor.obj ⟨op S⟩)
      (g : fib[P,⟨op S⟩].obj w ⟶ fib[P,⟨op S⟩].obj w')
      (b : S ⟶ U) (θ : fib[P,⟨op S⟩].obj w' ⟶ fib[t,⟨op S⟩].obj ⟨⟨b⟩⟩) :
      V S w b (g ≫ θ) = (m.point a S w ≫ m.familyMap (fib[a,⟨op S⟩].map g)) ≫
        m.familyMap (fib[a,⟨op S⟩].map θ) := by
    unfold V CurveStackModel.familyMap
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, familyHom_comp,
      Over.comp_left, Category.assoc]
  have := D.isGroupoid
  refine nodeChartCartesian (A := pull(a,q)) (D := D) (d := t) (π := P) (v := v)
    h o.symm E ?_ ev ?_ ?_
  · intro S w b θ
    have hb : (J b).base = b ≫ u :=
      (Category.comp_id (nodeChartArrow (b ≫ u)).base).symm.trans (nodeChartArrow (b ≫ u)).fiber.eq.symm
    unfold E
    erw [Category.assoc, (HodgeAtoms.markedCurveTotalMap_cartesian (J b)).1.w, ← Category.assoc]
    have eq := congrArg InducedCategory.Hom.hom (base S w b θ)
    exact (congrArg (· ≫ yoneda.map (J b).base) eq).trans
      ((Category.id_comp _).trans ((congrArg yoneda.map hb).trans (yoneda.map_comp b u)))
  · intro S k w θ hθ
    let x := fib[v,⟨op S⟩].obj ⟨⟨k⟩⟩
    let c := cellAt o.inv ⟨op S⟩ ⟨⟨k⟩⟩
    have hV : V S x (k ≫ p) c = V S w (k ≫ p) θ := by
      apply InducedCategory.hom_ext
      apply (HodgeAtoms.markedCurveTotalMap_cartesian (J (k ≫ p))).1.hom_ext
      · exact (ev S k).trans hθ.symm
      · exact congrArg InducedCategory.Hom.hom ((base S x _ c).trans (base S w _ θ).symm)
    let g := c ≫ inv θ
    have eg : g ≫ θ = c := by unfold g; rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hl : m.point a S x ≫ m.familyMap (fib[a,⟨op S⟩].map g) = m.point a S w := by
      have hl' := L S x w g _ θ
      rw [eg, hV] at hl'
      let M : Family n S ⥤ AlgSpace.{0} := {
        obj := fun z => (familyOf z).space.left
        map := fun l => (familyHom l).left
        map_id := fun z => by rw [familyHom_id]; rfl
        map_comp := fun f g => by rw [familyHom_comp, Over.comp_left] }
      exact (cancel_mono ((fib[a,⟨op S⟩] ⋙ fib[m.b,⟨op S⟩] ⋙ M).map θ)).mp hl'.symm
    obtain ⟨l,hl,hu⟩ := nodePointLift m a S x w g hl
    refine ⟨l, ?_, fun z hz => hu z ((cancel_mono θ).mp (hz.trans eg.symm))⟩
    exact (congrArg (· ≫ θ) hl).trans eg
  · intro S k w θ l hl
    have heq := nodePointVertical m a S l
    have hh := L S (fib[v,⟨op S⟩].obj ⟨⟨k⟩⟩) w (fib[P,⟨op S⟩].map l) _ θ
    rw [hl] at hh
    change m.point a S _ ≫ m.familyMap (fib[a,⟨op S⟩].map (fib[P,⟨op S⟩].map l)) = _ at heq
    rw [heq] at hh
    exact (congrArg (fun z => z.hom ≫ HodgeAtoms.markedCurveTotalMap (J (k ≫ p))) hh.symm).trans (ev S k)

end HodgeAtoms.Stack
