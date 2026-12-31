module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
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

theorem nodeChartSections {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {T U X : Scheme.{0}} (d : StackInGroupoids.Hom (schemeStack T) D)
    (u : U ⟶ T) (p : X ⟶ U)
    (f : yoneda.obj X ⟶ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj)
    (h : f ≫ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.hom.hom =
      yoneda.map p ≫ yoneda.map u) :
    let t := (schemeStackMap p).vcomp ((schemeStackMap u).vcomp d)
    ∃ r : ∀ z : CoGrothendieck (schemeStack X).toSchPseudofunctor, AlgSpace.ofScheme.obj z.base ⟶
        (m.family (fib[a,⟨op z.base⟩].obj (fib[t,⟨op z.base⟩].obj z.fiber))).space.left,
      (∀ z, r z ≫ (m.family (fib[a,⟨op z.base⟩].obj (fib[t,⟨op z.base⟩].obj z.fiber))).space.hom = 𝟙 _) ∧
      (∀ {z w : CoGrothendieck (schemeStack X).toSchPseudofunctor} (g : z ⟶ w),
        (r z).hom ≫ HodgeAtoms.markedCurveTotalMap
          ((CoGrothendieck.map (a.vcomp m.b)).map ((CoGrothendieck.map t).map g)) =
        yoneda.map g.base ≫ (r w).hom) ∧
      ∀ (S : Scheme.{0}) (k : S ⟶ X), (r ⟨S,⟨⟨k⟩⟩⟩).hom ≫
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
          ((CoGrothendieck.map d).map (nodeChartArrow ((k ≫ p) ≫ u)))) =
        yoneda.map k ≫ f := by
  intro t
  let P := CoGrothendieck.map (schemeStackMap p) ⋙ CoGrothendieck.map (schemeStackMap u)
  let F := CoGrothendieck.map d ⋙ CoGrothendieck.map (a.vcomp m.b)
  let e (z : CoGrothendieck (schemeStack X).toSchPseudofunctor) :
      P.obj z ⟶ ⟨T,⟨⟨𝟙 T⟩⟩⟩ := nodeChartArrow ((z.fiber.down.as ≫ p) ≫ u)
  let H (z) := (HodgeAtoms.markedCurveTotalMap_cartesian (F.map (e z))).1
  have comm (z : CoGrothendieck (schemeStack X).toSchPseudofunctor) : (yoneda.map z.fiber.down.as ≫ f) ≫
      (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.hom.hom =
      𝟙 _ ≫ yoneda.map (F.map (e z)).base := by
    have he : (F.map (e z)).base = ((z.fiber.down.as ≫ p) ≫ u) :=
      (Category.comp_id (e z).base).symm.trans (e z).fiber.eq.symm
    rw [he]
    rw [Category.assoc, h, Category.id_comp, yoneda.map_comp, yoneda.map_comp, Category.assoc]
  let R (z) := (H z).lift _ _ (comm z)
  refine ⟨fun z => InducedCategory.homMk (R z), fun z => ?_, ?_, fun S k => ?_⟩
  · apply InducedCategory.hom_ext
    exact (H z).lift_snd _ _ (comm z)
  · intro z w g
    have hg : P.map g ≫ e w = e z := (nonempty_isTerminal_schemeStack_id T).some.hom_ext _ _
    have ht : (CoGrothendieck.map t).map g = (CoGrothendieck.map d).map (P.map g) := by
      exact (coGrothendieck_map_comp_map (schemeStackMap p) ((schemeStackMap u).vcomp d) g).trans
        (coGrothendieck_map_comp_map (schemeStackMap u) d ((CoGrothendieck.map (schemeStackMap p)).map g))
    rw [ht]
    change R z ≫ HodgeAtoms.markedCurveTotalMap (F.map (P.map g)) = yoneda.map g.base ≫ R w
    apply (H w).hom_ext
    · rw [Category.assoc, ← HodgeAtoms.markedCurveTotalMap_comp, ← F.map_comp, hg,
        Category.assoc]
      unfold R
      rw [IsPullback.lift_fst, IsPullback.lift_fst, ← Category.assoc, ← yoneda.map_comp]
      exact congrArg (fun k => yoneda.map k ≫ f) g.fiber.eq
    · rw [Category.assoc, (HodgeAtoms.markedCurveTotalMap_cartesian (F.map (P.map g))).1.w,
        ← Category.assoc, Category.assoc (yoneda.map g.base)]
      unfold R
      rw [IsPullback.lift_snd, IsPullback.lift_snd]
      exact (Category.id_comp (yoneda.map g.base)).trans (Category.comp_id _).symm
  · exact (H ⟨S,⟨⟨k⟩⟩⟩).lift_fst _ _ (comm _)

end HodgeAtoms.Stack
