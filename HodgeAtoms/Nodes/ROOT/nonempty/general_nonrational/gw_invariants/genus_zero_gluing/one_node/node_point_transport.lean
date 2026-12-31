module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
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


local notation "pull(" a "," q ")" => twoFibreProductStack a q
local notation "π(" a "," q ")" => pulledCurves a q
set_option quotPrecheck false
local notation "snd(" a "," q ")" => TauCeti.Stack.twoFiberProduct.snd.{1,0} a q

/-- Points in two pullbacks of the same curve agree under compatible arrows
on the base and on the universal curve. -/
theorem nodePointTransport {n : ℕ} {B C D E : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (a : StackInGroupoids.Hom D B) (b : StackInGroupoids.Hom E B)
    (T : Scheme.{0}) (x : pull(a,q).toSchPseudofunctor.obj ⟨op T⟩)
    (y : pull(b,q).toSchPseudofunctor.obj ⟨op T⟩)
    (g : fib[a,⟨op T⟩].obj (fib[π(a,q),⟨op T⟩].obj x) ⟶ fib[b,⟨op T⟩].obj (fib[π(b,q),⟨op T⟩].obj y))
    (k : fib[snd(a,q),⟨op T⟩].obj x ⟶ fib[snd(b,q),⟨op T⟩].obj y)
    (h : g = cellAt (twoFibreProductComm a q).hom ⟨op T⟩ x ≫ fib[q,⟨op T⟩].map k ≫
      cellAt (twoFibreProductComm b q).inv ⟨op T⟩ y) :
    m.point a T x ≫ m.familyMap g = m.point b T y := by
  let t := LocallyDiscrete.mk (op T)
  let X := fib[snd(a,q),t].obj x
  let Y := fib[snd(b,q),t].obj y
  let L : Family n T ⥤ AlgSpace.{0} := {
    obj := fun z => (familyOf z).space.left
    map := fun l => (familyHom l).left
    map_id := fun z => by rw [familyHom_id]; rfl
    map_comp := fun f g => by rw [familyHom_comp, Over.comp_left] }
  let M := fib[m.b,t] ⋙ L
  let u := twoFibreProductComm a q
  let v := twoFibreProductComm b q
  have hi : cellAt u.inv t x ≫ cellAt u.hom t x = 𝟙 _ :=
    congrArg (fun r => cellAt r t x) u.inv_hom_id
  have hn := (m.comm.inv.as.app t).toNatTrans.naturality k
  change (fib[m.c,t].map k).hom ≫ cellAt m.comm.inv t Y =
    cellAt m.comm.inv t X ≫ fib[m.b,t].map (fib[q,t].map k) at hn
  have hs : (fib[m.c,t].obj X).val.section_ ≫ L.map (fib[m.c,t].map k).hom =
      (fib[m.c,t].obj Y).val.section_ :=
    congrArg SplitEpi.section_ (fib[m.c,t].map k).map_val
  rw [m.point_eq, m.point_eq]
  change ((fib[m.c,t].obj X).val.section_ ≫ L.map (cellAt m.comm.inv t X) ≫
    M.map (cellAt u.inv t x)) ≫ M.map g =
    (fib[m.c,t].obj Y).val.section_ ≫ L.map (cellAt m.comm.inv t Y) ≫ M.map (cellAt v.inv t y)
  rw [Category.assoc, Category.assoc, ← M.map_comp, h, ← Category.assoc (cellAt u.inv t x), hi, Category.id_comp, M.map_comp]
  change _ ≫ _ ≫ L.map (fib[m.b,t].map (fib[q,t].map k)) ≫ _ = _
  rw [← Category.assoc (L.map _), ← L.map_comp, ← hn, L.map_comp, Category.assoc (L.map _), ← Category.assoc, hs]

end HodgeAtoms.Stack
