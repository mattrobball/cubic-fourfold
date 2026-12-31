module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_point
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.point_pullback
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childT_translationQuotient.slice_total_square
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
private theorem bigJFixed_test_cell {U X : Scheme.{0}} (u : U ⟶ T) (p : X ⟶ U)
    (v : StackInGroupoids.Hom (schemeStack X) (twoFibreProductStack a q))
    (cell : Cell(schemeStack X,D; v.vcomp π(a,q),
      (schemeStackMap p).vcomp ((schemeStackMap u).vcomp d)))
    {z x : CoGrothendieck (schemeStack X).toSchPseudofunctor} (g : z ⟶ x) :
  let P := CoGrothendieck.map (schemeStackMap p) ⋙ CoGrothendieck.map (schemeStackMap u)
  let F := CoGrothendieck.map d ⋙ CoGrothendieck.map (a.vcomp m.b)
  let c (z : CoGrothendieck (schemeStack X).toSchPseudofunctor) :=
    m.familyMap (fib[a,⟨op z.base⟩].map ((cell.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber))
    let l := (CoGrothendieck.map (a.vcomp m.b)).map ((CoGrothendieck.map π(a,q)).map
      ((CoGrothendieck.map v).map g))
    HodgeAtoms.markedCurveTotalMap l ≫ (c x).hom = (c z).hom ≫
      HodgeAtoms.markedCurveTotalMap (F.map (P.map g)) := by
    intro P F c l
    have h := HodgeAtoms.markedCurveTotalMap_cell (cell.hom ▷ (a.vcomp m.b)) g
    let t := (schemeStackMap p).vcomp ((schemeStackMap u).vcomp d)
    have h₁ : (CoGrothendieck.map ((v.vcomp π(a,q)).vcomp (a.vcomp m.b))).map g = l :=
      (coGrothendieck_map_comp_map (v.vcomp π(a,q)) (a.vcomp m.b) g).trans
        (congrArg (CoGrothendieck.map (a.vcomp m.b)).map (coGrothendieck_map_comp_map v π(a,q) g))
    have ht : (CoGrothendieck.map t).map g = (CoGrothendieck.map d).map (P.map g) :=
      (coGrothendieck_map_comp_map (schemeStackMap p) ((schemeStackMap u).vcomp d) g).trans
        (coGrothendieck_map_comp_map (schemeStackMap u) d ((CoGrothendieck.map (schemeStackMap p)).map g))
    have h₂ : (CoGrothendieck.map (t.vcomp (a.vcomp m.b))).map g = F.map (P.map g) :=
      (coGrothendieck_map_comp_map t (a.vcomp m.b) g).trans
        (congrArg (CoGrothendieck.map (a.vcomp m.b)).map ht)
    rw [markedCurveTotalMap_def, markedCurveTotalMap_def] at h
    change HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map ((v.vcomp π(a,q)).vcomp (a.vcomp m.b))).map g) ≫
        (c x).hom = (c z).hom ≫ HodgeAtoms.markedCurveTotalMap
          ((CoGrothendieck.map (t.vcomp (a.vcomp m.b))).map g) at h
    rw [h₁, h₂] at h
    exact h

private theorem bigJFixed_test_base {U X : Scheme.{0}} (u : U ⟶ T) (p : X ⟶ U)
    (v : StackInGroupoids.Hom (schemeStack X) (twoFibreProductStack a q))
    (cell : Cell(schemeStack X,D; v.vcomp π(a,q),
      (schemeStackMap p).vcomp ((schemeStackMap u).vcomp d))) :
  let P := CoGrothendieck.map (schemeStackMap p) ⋙ CoGrothendieck.map (schemeStackMap u)
  let F := CoGrothendieck.map d ⋙ CoGrothendieck.map (a.vcomp m.b)
  let e (z : CoGrothendieck (schemeStack X).toSchPseudofunctor) :
      P.obj z ⟶ ⟨T,⟨⟨𝟙 T⟩⟩⟩ := nodeChartArrow ((z.fiber.down.as ≫ p) ≫ u)
  let x : CoGrothendieck (schemeStack X).toSchPseudofunctor := ⟨X,⟨⟨𝟙 X⟩⟩⟩
  let pt (z : CoGrothendieck (schemeStack X).toSchPseudofunctor) :=
    m.point a z.base (fib[v,⟨op z.base⟩].obj z.fiber)
  let c (z : CoGrothendieck (schemeStack X).toSchPseudofunctor) :=
    m.familyMap (fib[a,⟨op z.base⟩].map ((cell.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber))
  ((pt x).hom ≫ (c x).hom ≫ HodgeAtoms.markedCurveTotalMap (F.map (e x))) ≫
    (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.hom.hom = yoneda.map (p ≫ u) := by
  intro P F e x pt c
  · have he : (F.map (e x)).base = p ≫ u := by
      exact (Category.comp_id (e x).base).symm.trans ((e x).fiber.eq.symm.trans
        (congrArg (· ≫ u) (Category.id_comp p)))
    have hc := congrArg InducedCategory.Hom.hom (Over.w (familyHom
      (fib[m.b,⟨op X⟩].map (fib[a,⟨op X⟩].map
        ((cell.hom.as.app ⟨op X⟩).toNatTrans.app x.fiber)))))
    have hs := congrArg InducedCategory.Hom.hom ((nodeFamilyPoint m a).1 X (fib[v,⟨op X⟩].obj x.fiber))
    rw [Category.assoc, Category.assoc]
    refine (congrArg (fun l => (pt x).hom ≫ (c x).hom ≫ l)
      (HodgeAtoms.markedCurveTotalMap_cartesian (F.map (e x))).1.w).trans ?_
    rw [← Category.assoc (c x).hom, ← Category.assoc (pt x).hom]
    have hsec : (pt x).hom ≫ (c x).hom ≫
        (familyOf (F.obj (P.obj x)).fiber).space.hom.hom = 𝟙 _ :=
      (congrArg ((pt x).hom ≫ ·) hc).trans hs
    rw [hsec, Category.id_comp, he]

private theorem bigJFixed_test_naturality {U X : Scheme.{0}} (u : U ⟶ T) (p : X ⟶ U)
    (v : StackInGroupoids.Hom (schemeStack X) (twoFibreProductStack a q))
    (cell : Cell(schemeStack X,D; v.vcomp π(a,q),
      (schemeStackMap p).vcomp ((schemeStackMap u).vcomp d)))
    {z x : CoGrothendieck (schemeStack X).toSchPseudofunctor} (g : z ⟶ x) :
  let P := CoGrothendieck.map (schemeStackMap p) ⋙ CoGrothendieck.map (schemeStackMap u)
  let F := CoGrothendieck.map d ⋙ CoGrothendieck.map (a.vcomp m.b)
  let e (z : CoGrothendieck (schemeStack X).toSchPseudofunctor) :
      P.obj z ⟶ ⟨T,⟨⟨𝟙 T⟩⟩⟩ := nodeChartArrow ((z.fiber.down.as ≫ p) ≫ u)
  let pt (z : CoGrothendieck (schemeStack X).toSchPseudofunctor) :=
    m.point a z.base (fib[v,⟨op z.base⟩].obj z.fiber)
  let c (z : CoGrothendieck (schemeStack X).toSchPseudofunctor) :=
    m.familyMap (fib[a,⟨op z.base⟩].map ((cell.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber))
  (pt z).hom ≫ (c z).hom ≫ HodgeAtoms.markedCurveTotalMap (F.map (e z)) =
    yoneda.map g.base ≫ (pt x).hom ≫ (c x).hom ≫ HodgeAtoms.markedCurveTotalMap (F.map (e x)) := by
    intro P F e pt c
    have hg : P.map g ≫ e x = e z := (nonempty_isTerminal_schemeStack_id T).some.hom_ext _ _
    let l := (CoGrothendieck.map (a.vcomp m.b)).map ((CoGrothendieck.map π(a,q)).map
      ((CoGrothendieck.map v).map g))
    have h := bigJFixed_test_cell m a d u p v cell g
    change HodgeAtoms.markedCurveTotalMap l ≫ (c x).hom = (c z).hom ≫ HodgeAtoms.markedCurveTotalMap (F.map (P.map g)) at h
    have hpt : (pt z).hom ≫ HodgeAtoms.markedCurveTotalMap l = yoneda.map g.base ≫ (pt x).hom :=
      (nodeFamilyPoint m a).2 ((CoGrothendieck.map v).map g)
    rw [← hg, F.map_comp, HodgeAtoms.markedCurveTotalMap_comp, ← Category.assoc (c z).hom,
      ← h, Category.assoc, ← Category.assoc, hpt, Category.assoc]

/-- Reading the chart at the identity determines its family map on every test scheme. -/
theorem bigJFixed_test_value {U X : Scheme.{0}} (u : U ⟶ T) (p : X ⟶ U)
    (v : StackInGroupoids.Hom (schemeStack X) (twoFibreProductStack a q))
    (cell : Cell(schemeStack X,D; v.vcomp π(a,q),
      (schemeStackMap p).vcomp ((schemeStackMap u).vcomp d)))
    (_cart : IsTwoCartesianWithCell (F := twoFibreProductStack a q) (X := D)
      (F' := schemeStack X) (X' := schemeStack U)
      π(a,q) ((schemeStackMap u).vcomp d) v (schemeStackMap p) cell) :
    ∃ f : yoneda.obj X ⟶ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.left.obj,
      f ≫ (m.family (fib[a,⟨op T⟩].obj (fib[d,⟨op T⟩].obj ⟨⟨𝟙 T⟩⟩))).space.hom.hom =
        yoneda.map (p ≫ u) ∧
    ∀ (S : Scheme.{0}) (k : S ⟶ X),
    (m.point a S (fib[v,⟨op S⟩].obj ⟨⟨k⟩⟩)).hom ≫
      (m.familyMap (fib[a,⟨op S⟩].map ((cell.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨k⟩⟩))).hom ≫
        HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
          ((CoGrothendieck.map d).map (nodeChartArrow ((k ≫ p) ≫ u)))) =
        yoneda.map k ≫ f := by
  let P := CoGrothendieck.map (schemeStackMap p) ⋙ CoGrothendieck.map (schemeStackMap u)
  let F := CoGrothendieck.map d ⋙ CoGrothendieck.map (a.vcomp m.b)
  let e (z : CoGrothendieck (schemeStack X).toSchPseudofunctor) :
      P.obj z ⟶ ⟨T,⟨⟨𝟙 T⟩⟩⟩ := nodeChartArrow ((z.fiber.down.as ≫ p) ≫ u)
  let x : CoGrothendieck (schemeStack X).toSchPseudofunctor := ⟨X,⟨⟨𝟙 X⟩⟩⟩
  let pt (z : CoGrothendieck (schemeStack X).toSchPseudofunctor) :=
    m.point a z.base (fib[v,⟨op z.base⟩].obj z.fiber)
  let c (z : CoGrothendieck (schemeStack X).toSchPseudofunctor) :=
    m.familyMap (fib[a,⟨op z.base⟩].map ((cell.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber))
  refine ⟨(pt x).hom ≫ (c x).hom ≫ HodgeAtoms.markedCurveTotalMap (F.map (e x)), ?_, ?_⟩
  · exact bigJFixed_test_base m a d u p v cell
  · intro S k
    let z : CoGrothendieck (schemeStack X).toSchPseudofunctor := ⟨S,⟨⟨k⟩⟩⟩
    let g : z ⟶ x := nodeChartArrow k
    have gk : g.base = k := (Category.comp_id g.base).symm.trans g.fiber.eq.symm
    have h := bigJFixed_test_naturality m a d u p v cell g
    dsimp only at h
    rw [gk] at h
    exact h

end HodgeAtoms.Stack
