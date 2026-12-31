module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map.curve_point
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- An arrow in a pulled back universal curve carries the section attached
to the source point to that of the target point. -/
theorem curveSection_transport {n : ℕ} {B C : SchPseudofunctor.{0}}
    (b : B ⟶ markedCurveStack.{0} n)
    (c : C ⟶ (universalPrestableCurve.{0} n).data.curve) (q : C ⟶ B)
    (e : q ≫ b ≅ c ≫ (universalPrestableCurve.{0} n).data.projection)
    (T : Scheme.{0}) :
    let V := LocallyDiscrete.mk (op T)
    ∀ {x y : B.obj V} {u v : C.obj V} (i : x ≅ fib[q,V].obj u) (j : y ≅ fib[q,V].obj v)
      (f : x ⟶ y) (l : u ⟶ v), f ≫ j.hom = i.hom ≫ fib[q,V].map l →
      ((fib[c,V].obj u).val.section_.hom ≫
        (familyHom (T := T) (cellAt e.inv V u ≫ fib[b,V].map i.inv)).left.hom) ≫
        (familyHom (T := T) (fib[b,V].map f)).left.hom =
      (fib[c,V].obj v).val.section_.hom ≫
        (familyHom (T := T) (cellAt e.inv V v ≫ fib[b,V].map j.inv)).left.hom := by
  intro V x y u v i j f l h
  let π := (universalPrestableCurve.{0} n).data.projection
  have hw : i.inv ≫ f = fib[q,V].map l ≫ j.inv := by
    apply (cancel_mono j.hom).mp
    rw [Category.assoc, h, i.inv_hom_id_assoc, Category.assoc, j.inv_hom_id, Category.comp_id]
  have hn : fib[π,V].map (fib[c,V].map l) ≫ cellAt e.inv V v =
      cellAt e.inv V u ≫ fib[b,V].map (fib[q,V].map l) :=
    (e.inv.as.app V).toNatTrans.naturality l
  have hs : (fib[c,V].obj u).val.section_.hom ≫
      (familyHom (T := T) (fib[π,V].map (fib[c,V].map l))).left.hom =
        (fib[c,V].obj v).val.section_.hom :=
    congrArg (fun s => s.section_.hom) (fib[c,V].map l).map_val
  have he : (cellAt e.inv V u ≫ fib[b,V].map i.inv) ≫ fib[b,V].map f =
      fib[π,V].map (fib[c,V].map l) ≫ cellAt e.inv V v ≫ fib[b,V].map j.inv := by
    rw [Category.assoc, ← CategoryTheory.Functor.map_comp, hw, CategoryTheory.Functor.map_comp,
      ← Category.assoc, ← hn, Category.assoc]
  rw [Category.assoc, ← familyHom_comp_left_hom, he, familyHom_comp_left_hom, ← Category.assoc, hs]

end HodgeAtoms.Stack
