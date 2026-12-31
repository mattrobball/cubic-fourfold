module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.section_natural
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- In product coordinates on the prestable charts, an arrow of the base
carrying one universal section to another lifts uniquely to the universal curve. -/
theorem mixedChartPointLift {n : ℕ} {B C M : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (b : B.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (c : C.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e : q ≫ b ≅ c ≫ (universalPrestableCurve.{0} n).data.projection)
    (hb : ∀ V, (fib[b,V].prod' fib[s,V]).IsEquivalence)
    (hc : ∀ V, (fib[c,V].prod' (fib[q,V] ⋙ fib[s,V])).IsEquivalence)
    (T : Scheme.{0}) :
    let V := LocallyDiscrete.mk (op T)
    let U := twoFibreProductStack p q
    let pt := fun x : U.toSchPseudofunctor.obj V =>
      (fib[c,V].obj x.snd).val.section_.hom ≫
        (familyHom (T := T) (cellAt e.inv V x.snd ≫ fib[b,V].map x.iso.inv)).left.hom
    ∀ (x y : U.toSchPseudofunctor.obj V) (f : x.fst ⟶ y.fst),
      pt x ≫ (familyHom (T := T) (fib[b,V].map (fib[p,V].map f))).left.hom = pt y →
      ∃! l : x ⟶ y, l.fst = f := by
  intro V U pt x y f hf
  let m : CurveStackModel n q s := ⟨b,c,e,hb,hc⟩
  have hp (w : U.toSchPseudofunctor.obj V) : (m.point p T w).hom = pt w := by
    rw [m.point_eq]
    dsimp only [pt]
    rw [familyHom_comp_left_hom]
    rfl
  refine nodePointLift m p T x y f ?_
  apply InducedCategory.hom_ext
  change (m.point p T x).hom ≫ (familyHom (T := T)
    (fib[b,V].map (fib[p,V].map f))).left.hom = (m.point p T y).hom
  rw [hp, hp]
  exact hf

end HodgeAtoms.Stack
