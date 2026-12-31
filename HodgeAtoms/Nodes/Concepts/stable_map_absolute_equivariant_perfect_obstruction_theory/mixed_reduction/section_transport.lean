module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.section_natural
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- On the kernel pair of the common curve over the mixed curve, the
mixed arrow carries the original section to the second original section
through any compatible comparison of classifiers. -/
theorem mixedSectionTransport {n : ℕ} {B C M : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (b : B.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (c : C.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e : q ≫ b ≅ c ≫ (universalPrestableCurve.{0} n).data.projection)
    (T : Scheme.{0}) :
    let V := LocallyDiscrete.mk (op T)
    let U := twoFibreProductStack p q
    let pt := fun x : U.toSchPseudofunctor.obj V =>
      (fib[c,V].obj x.snd).val.section_.hom ≫
        (familyHom (T := T) (cellAt e.inv V x.snd ≫ fib[b,V].map x.iso.inv)).left.hom
    ∀ {x y : U.toSchPseudofunctor.obj V} (l : x ⟶ y)
      {A D : (markedCurveStack.{0} n).obj V}
      (w : fib[b,V].obj (fib[p,V].obj x.fst) ≅ A)
      (v : fib[b,V].obj (fib[p,V].obj y.fst) ≅ D) (t : A ⟶ D)
      (σ : yoneda.obj T ⟶ (familyOf (T := T) A).space.left.obj)
      (τ : yoneda.obj T ⟶ (familyOf (T := T) D).space.left.obj),
      pt x ≫ (familyHom (T := T) w.hom).left.hom = σ →
      pt y ≫ (familyHom (T := T) v.hom).left.hom = τ →
      t = w.inv ≫ fib[b,V].map (fib[p,V].map l.fst) ≫ v.hom →
      σ ≫ (familyHom (T := T) t).left.hom = τ := by
  intro V U pt x y l A D w v t σ τ hx hy ht
  have h : pt x ≫ (familyHom (T := T) (fib[b,V].map (fib[p,V].map l.fst))).left.hom =
      pt y := curveSection_transport b c q e T x.iso y.iso _ l.snd l.w
  rw [← hx, ← hy, Category.assoc, ← familyHom_comp_left_hom, ht,
    w.hom_inv_id_assoc, familyHom_comp_left_hom, ← Category.assoc, h]

end HodgeAtoms.Stack
