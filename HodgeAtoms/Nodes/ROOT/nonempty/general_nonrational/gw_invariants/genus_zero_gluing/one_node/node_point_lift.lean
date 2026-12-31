module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_curve_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change.api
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

theorem nodePointLift {n : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B) (T : Scheme.{0})
    (x y : pull(a,q).toSchPseudofunctor.obj ⟨op T⟩)
    (g : fib[π(a,q),⟨op T⟩].obj x ⟶ fib[π(a,q),⟨op T⟩].obj y)
    (h : m.point a T x ≫ m.familyMap (fib[a,⟨op T⟩].map g) = m.point a T y) :
    ∃! f : x ⟶ y, fib[π(a,q),⟨op T⟩].map f = g := by
  let t := LocallyDiscrete.mk (op T)
  let r := TauCeti.Stack.twoFiberProduct.snd.{1,0} a q
  let u := twoFibreProductComm a q
  have sq : IsTwoCartesianWithCell (F := D) (X := B) (F' := pull(a,q)) (X' := C)
      a q π(a,q) r u := by
    obtain ⟨_,ha,hf,hs,hc,_⟩ := stackTwoFibreProductCartesianCell a q
    exact IsTwoCartesianWithCell.of_square (stackTwoFibreProductCartesianSquare a q) ha
      (heq_of_eq hf) (heq_of_eq hs) (heq_of_eq hc)
  have pts := isTwoCartesianWithCell_iff_points.mp sq
  let b := cellAt u.inv t x ≫ fib[a,t].map g ≫ cellAt u.hom t y
  have hi (w : pull(a,q).toSchPseudofunctor.obj t) :
      cellAt u.hom t w ≫ cellAt u.inv t w = 𝟙 _ :=
    congrArg (fun l => cellAt l t w) u.hom_inv_id
  have ih (w : pull(a,q).toSchPseudofunctor.obj t) :
      cellAt u.inv t w ≫ cellAt u.hom t w = 𝟙 _ :=
    congrArg (fun l => cellAt l t w) u.inv_hom_id
  let X := fib[r,t].obj x
  let Y := fib[r,t].obj y
  have hb : (fib[m.c,t].obj X).val.section_ ≫
      (familyHom (cellAt m.comm.inv t X ≫ fib[m.b,t].map b ≫ cellAt m.comm.hom t Y)).left =
      (fib[m.c,t].obj Y).val.section_ := by
    let L : Family n T ⥤ AlgSpace.{0} := {
      obj := fun z => (familyOf z).space.left
      map := fun l => (familyHom l).left
      map_id := fun z => by rw [familyHom_id]; rfl
      map_comp := fun f g => by rw [familyHom_comp, Over.comp_left] }
    let M := fib[m.b,t] ⋙ L
    rw [m.point_eq, m.point_eq] at h
    change ((fib[m.c,t].obj X).val.section_ ≫ L.map (cellAt m.comm.inv t X) ≫
        M.map (cellAt u.inv t x)) ≫ M.map (fib[a,t].map g) =
      (fib[m.c,t].obj Y).val.section_ ≫ L.map (cellAt m.comm.inv t Y) ≫ M.map (cellAt u.inv t y) at h
    have ec : cellAt m.comm.inv t Y ≫ cellAt m.comm.hom t Y = 𝟙 _ :=
      congrArg (fun l => cellAt l t Y) m.comm.inv_hom_id
    change _ ≫ L.map _ = _
    rw [L.map_comp, L.map_comp]
    change _ ≫ _ ≫ M.map b ≫ _ = _
    unfold b
    rw [M.map_comp, M.map_comp, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      Category.assoc _ (L.map (cellAt m.comm.inv t X)), ← Category.assoc _ (M.map (fib[a,t].map g)), h]
    simp only [Category.assoc, ← M.map_comp, ih]
    erw [M.map_id, Category.id_comp, ← L.map_comp, ec, L.map_id, Category.comp_id]
  obtain ⟨l,hl,hu⟩ := nodeCurveArrow m T X Y b hb
  obtain ⟨f,hf,hr⟩ := pts.2.1 t x y g l (by
    rw [hl]
    unfold b
    rw [← Category.assoc, hi, Category.id_comp])
  refine ⟨f,hf,fun k hk => pts.1 t x y k f (hk.trans hf.symm) ?_⟩
  rw [hr]
  apply hu
  have hn := (u.hom.as.app t).toNatTrans.naturality k
  change fib[a,t].map (fib[π(a,q),t].map k) ≫ cellAt u.hom t y =
    cellAt u.hom t x ≫ fib[q,t].map (fib[r,t].map k) at hn
  unfold b
  rw [← hk, hn, ← Category.assoc, ih, Category.id_comp]

end HodgeAtoms.Stack
