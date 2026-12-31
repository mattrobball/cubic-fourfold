module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_point
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.point_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support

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

theorem nodeChartNatural {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {k : ℕ} {B' C' : StackInGroupoids.{0}} {q' : StackInGroupoids.Hom C' B'}
    {s' : StackInGroupoids.Hom B' (schemeStack (Spec (.of ℂ)))}
    (m' : CurveStackModel k q' s') (a' : StackInGroupoids.Hom D B')
    (i : ∀ z : CoGrothendieck D.toSchPseudofunctor,
      (m.family (fib[a,⟨op z.base⟩].obj z.fiber)).space ⟶
      (m'.family (fib[a',⟨op z.base⟩].obj z.fiber)).space)
    (hn : ∀ {z w : CoGrothendieck D.toSchPseudofunctor} (e : z ⟶ w),
      (i z).left.hom ≫ HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a'.vcomp m'.b)).map e) =
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map e) ≫ (i w).left.hom)
    {X : Scheme.{0}} {z w : D.toSchPseudofunctor.obj ⟨op X⟩} (t : z ⟶ w)
    {v : CoGrothendieck D.toSchPseudofunctor}
    (e : (CoGrothendieck.mk X w : CoGrothendieck D.toSchPseudofunctor) ⟶ v) :
    (i ⟨X,z⟩).left.hom ≫ (m'.familyMap (fib[a',⟨op X⟩].map t)).hom ≫
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a'.vcomp m'.b)).map e) =
    (m.familyMap (fib[a,⟨op X⟩].map t)).hom ≫
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map e) ≫ (i v).left.hom := by
  have h := hn ((CoGrothendieck.ι D.toSchPseudofunctor X).map t)
  rw [coGrothendieck_map_ι_map, coGrothendieck_map_ι_map] at h
  erw [HodgeAtoms.markedCurveTotalMap_ι, HodgeAtoms.markedCurveTotalMap_ι] at h
  rw [← hn e, ← Category.assoc, ← Category.assoc (m.familyMap _).hom]
  exact congrArg (· ≫ HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a'.vcomp m'.b)).map e)) h

theorem nodeChartLeg {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {T U X : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D)
    (u : U ⟶ T) (p : X ⟶ U)
    (f : yoneda.obj X ⟶ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj)
    (V : NodeChartRepresentation m a d u p f)
    {k : ℕ} {B' C' : StackInGroupoids.{0}} {q' : StackInGroupoids.Hom C' B'}
    {s' : StackInGroupoids.Hom B' (schemeStack (Spec (.of ℂ)))}
    (m' : CurveStackModel k q' s') (a' : StackInGroupoids.Hom D B')
    {Y : Scheme.{0}} {p' : Y ⟶ U}
    {f' : yoneda.obj Y ⟶ (m'.family (fib[a',⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj}
    (V' : NodeChartRepresentation m' a' d u p' f') (j : X ⟶ Y)
    (l : StackInGroupoids.Hom pull(a,q) pull(a',q'))
    (c : Cell(pull(a,q),D; π(a,q), l.vcomp π(a',q')))
    (i : ∀ z : CoGrothendieck D.toSchPseudofunctor,
      (m.family (fib[a,⟨op z.base⟩].obj z.fiber)).space ⟶
      (m'.family (fib[a',⟨op z.base⟩].obj z.fiber)).space)
    (hn : ∀ {z w : CoGrothendieck D.toSchPseudofunctor} (e : z ⟶ w),
      (i z).left.hom ≫ HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a'.vcomp m'.b)).map e) =
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map e) ≫ (i w).left.hom)
    (hp : ∀ (S : Scheme.{0}) (w : pull(a,q).toSchPseudofunctor.obj ⟨op S⟩),
      m'.point a' S (fib[l,⟨op S⟩].obj w) ≫
        m'.familyMap (fib[a',⟨op S⟩].map ((c.inv.as.app ⟨op S⟩).toNatTrans.app w)) =
      m.point a S w ≫ (i ⟨S,fib[π(a,q),⟨op S⟩].obj w⟩).left)
    (hpb : IsPullback f' (yoneda.map p')
      (m'.family (fib[a',⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.hom.hom (yoneda.map u))
    (hj : j ≫ p' = p)
    (he : yoneda.map j ≫ f' = f ≫ (i ⟨T,fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩⟩).left.hom) :
    IsTwoCartesian V.v (schemeStackMap j) l V'.v := by
  obtain ⟨j0, α, β, hcart0, hcell⟩ := nodeChartLift V.cart V'.cart l c
  have happ : ∀ {S0 S1 S2 : Scheme.{0}} (φ : S1 ⟶ S2) (k : S0 ⟶ S1),
      fib[schemeStackMap φ, ⟨op S0⟩].obj ⟨⟨k⟩⟩ = ⟨⟨k ≫ φ⟩⟩ := by
    intro S0 S1 S2 φ k
    apply ULift.ext
    apply Discrete.ext
    rw [schemeStackMap_point_down_as]
  have hj0 : j0 ≫ p' = p := by
    have h := Discrete.eq_of_hom (cellAt β.hom ⟨op X⟩ ⟨⟨𝟙 X⟩⟩)
    simp only [Pseudofunctor.StrongTrans.comp_app, CategoryTheory.Cat.Hom.comp_obj, happ,
      Category.id_comp] at h
    exact h
  have hph : (m'.point a' X (fib[l,⟨op X⟩].obj (fib[V.v,⟨op X⟩].obj ⟨⟨𝟙 X⟩⟩))).hom ≫
      (m'.familyMap (fib[a',⟨op X⟩].map
        (cellAt c.inv ⟨op X⟩ (fib[V.v,⟨op X⟩].obj ⟨⟨𝟙 X⟩⟩)))).hom =
    (m.point a X (fib[V.v,⟨op X⟩].obj ⟨⟨𝟙 X⟩⟩)).hom ≫
      (i ⟨X, fib[π(a,q),⟨op X⟩].obj (fib[V.v,⟨op X⟩].obj ⟨⟨𝟙 X⟩⟩)⟩).left.hom := by
    simpa using congrArg (fun t => t.hom) (hp X (fib[V.v,⟨op X⟩].obj ⟨⟨𝟙 X⟩⟩))
  let x := fib[V.v,⟨op X⟩].obj ⟨⟨𝟙 X⟩⟩
  let t := cellAt V.cell.hom ⟨op X⟩ ⟨⟨𝟙 X⟩⟩
  have hk := nodeChartValue m' a' d u V'
    (fib[schemeStackMap j0,⟨op X⟩].obj ⟨⟨𝟙 X⟩⟩)
    (w := fib[l,⟨op X⟩].obj x) (y := fib[schemeStackMap p,⟨op X⟩].obj ⟨⟨𝟙 X⟩⟩)
    (cellAt α.hom ⟨op X⟩ ⟨⟨𝟙 X⟩⟩) (cellAt β.hom ⟨op X⟩ ⟨⟨𝟙 X⟩⟩)
    (cellAt c.inv ⟨op X⟩ x ≫ t) (hcell ⟨op X⟩ ⟨⟨𝟙 X⟩⟩)
  unfold x t at hk
  rw [schemeStackMap_point_down_as, Category.id_comp, nodeFamilyMapComp,
    ← Category.assoc, ← Category.assoc, ← Category.assoc, hph] at hk
  let e := (CoGrothendieck.map d).map (nodeChartArrow (((𝟙 X) ≫ p) ≫ u))
  have hN := nodeChartNatural m a m' a' i hn t e
  have hV := V.value X (𝟙 X)
  rw [yoneda.map_id, Category.id_comp f] at hV
  have hkey : yoneda.map j0 ≫ f' = f ≫ (i ⟨T, fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩⟩).left.hom := by
    refine hk.trans (Eq.trans ?_ (congrArg (· ≫ (i ⟨T, fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩⟩).left.hom) hV))
    simp only [Category.assoc]
    exact congrArg ((m.point a X x).hom ≫ ·) hN
  have hjj : j0 = j := yoneda.map_injective (hpb.hom_ext (by rw [hkey, he])
    (by rw [← yoneda.map_comp, ← yoneda.map_comp, hj0, hj]))
  subst j0
  exact hcart0

end HodgeAtoms.Stack
