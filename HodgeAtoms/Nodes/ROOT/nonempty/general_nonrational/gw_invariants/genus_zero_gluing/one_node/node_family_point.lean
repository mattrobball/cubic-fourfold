module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.def.stack_layer.marked_curve_stack.total_map
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.point_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api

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

/-- The section of a point of the pulled-back curves is natural under the second projection
and the map to the universal curve. -/
theorem nodeFamilyPoint_secNat {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {z w : CoGrothendieck pull(a,q).toSchPseudofunctor} (f : z ⟶ w) :
    ((fib[m.c, ⟨op z.base⟩].obj
        (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q, ⟨op z.base⟩].obj z.fiber)).val.section_).hom ≫
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (m.c.vcomp (projection n))).map
        ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q)).map f)) =
    yoneda.map f.base ≫ ((fib[m.c, ⟨op w.base⟩].obj
        (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q, ⟨op w.base⟩].obj w.fiber)).val.section_).hom := by
  have h := universalCurve_section_totalMap
    ((CoGrothendieck.map m.c).map
      ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q)).map f))
  rw [← coGrothendieck_map_comp_map m.c
    (universalPrestableCurve.{0} n).data.projection, markedCurveTotalMap_def] at h
  exact h

/-- Naturality of the commutation cell of a curve model along an arrow of the pulled-back
curves. -/
theorem nodeFamilyPoint_commNat {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {z w : CoGrothendieck pull(a,q).toSchPseudofunctor} (f : z ⟶ w) :
    HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (m.c.vcomp (projection n))).map
        ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q)).map f)) ≫
      (MarkedCurveSections.familyHom ((m.comm.inv.as.app ⟨op w.base⟩).toNatTrans.app
        (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q, ⟨op w.base⟩].obj w.fiber))).left.hom =
    (MarkedCurveSections.familyHom ((m.comm.inv.as.app ⟨op z.base⟩).toNatTrans.app
        (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q, ⟨op z.base⟩].obj z.fiber))).left.hom ≫
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (q.vcomp m.b)).map
        ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q)).map f)) := by
  have h := markedCurveTotalMap_cell
    ((TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q) ◁ m.comm.inv) f
  rw [coGrothendieck_map_comp_map, coGrothendieck_map_comp_map,
    markedCurveTotalMap_def, markedCurveTotalMap_def] at h
  exact h

/-- Naturality of the commutation cell of the 2-fibre product, whiskered by the map of a
curve model to the stack of marked curves. -/
theorem nodeFamilyPoint_fibreNat {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B)
    {z w : CoGrothendieck pull(a,q).toSchPseudofunctor} (f : z ⟶ w) :
    HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (q.vcomp m.b)).map
        ((CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q)).map f)) ≫
      (MarkedCurveSections.familyHom (fib[m.b, ⟨op w.base⟩].map
        (((twoFibreProductComm a q).inv.as.app ⟨op w.base⟩).toNatTrans.app w.fiber))).left.hom =
    (MarkedCurveSections.familyHom (fib[m.b, ⟨op z.base⟩].map
        (((twoFibreProductComm a q).inv.as.app ⟨op z.base⟩).toNatTrans.app z.fiber))).left.hom ≫
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (a.vcomp m.b)).map
        ((CoGrothendieck.map π(a,q)).map f)) := by
  have h := markedCurveTotalMap_cell ((twoFibreProductComm a q).inv ▷ m.b) f
  rw [coGrothendieck_map_comp_map, coGrothendieck_map_comp_map,
    coGrothendieck_map_comp_map, coGrothendieck_map_comp_map,
    ← coGrothendieck_map_comp_map q m.b, ← coGrothendieck_map_comp_map a m.b,
    markedCurveTotalMap_def, markedCurveTotalMap_def] at h
  exact h

theorem nodeFamilyPoint {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B) :
    (∀ (T : Scheme.{0}) (w : pull(a,q).toSchPseudofunctor.obj ⟨op T⟩),
      m.point a T w ≫ (m.family (fib[a,⟨op T⟩].obj (fib[π(a,q),⟨op T⟩].obj w))).space.hom = 𝟙 _) ∧
    ∀ {z w : CoGrothendieck pull(a,q).toSchPseudofunctor} (f : z ⟶ w),
      (m.point a z.base z.fiber).hom ≫ HodgeAtoms.markedCurveTotalMap
        ((CoGrothendieck.map (a.vcomp m.b)).map ((CoGrothendieck.map π(a,q)).map f)) =
      yoneda.map f.base ≫ (m.point a w.base w.fiber).hom := by
  refine ⟨fun T w => ?_, fun {z w} f => ?_⟩
  · have h1 := Over.w (MarkedCurveSections.familyHom
      ((m.comm.inv.as.app ⟨op T⟩).toNatTrans.app
        (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q, ⟨op T⟩].obj w)))
    have h2 := Over.w (MarkedCurveSections.familyHom
      (fib[m.b, ⟨op T⟩].map (((twoFibreProductComm a q).inv.as.app ⟨op T⟩).toNatTrans.app w)))
    rw [m.point_eq a T w]
    simp only [CurveStackModel.familyMap, CurveStackModel.family, Category.assoc]
    erw [h2, h1]
    exact (fib[m.c, ⟨op T⟩].obj
      (fib[TauCeti.Stack.twoFiberProduct.snd.{1, 0} a q, ⟨op T⟩].obj w)).val.id
  · have h1 := nodeFamilyPoint_secNat m a f
    have h2 := nodeFamilyPoint_commNat m a f
    have h3 := nodeFamilyPoint_fibreNat m a f
    rw [← Category.comp_id (m.point a w.base w.fiber).hom, m.point_eq a z.base z.fiber,
      m.point_eq a w.base w.fiber]
    simp only [CurveStackModel.familyMap]
    exact comp_eq_of_four_squares _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 (Category.comp_id _).symm

end HodgeAtoms.Stack
