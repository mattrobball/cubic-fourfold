module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.section_natural
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.transport
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.point_lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.action_curve_point
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.point_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- Lift the prescribed action cell from the moduli stack to the curve.
Its projection is the original cell with the specified change of endpoint. -/
theorem curveActionCellLift {n : ℕ} {B C : StackInGroupoids.{0}}
    {G : Over (Spec (.of ℂ))} [GrpObj G] {M : StackOver (Spec (.of ℂ))}
    {p r : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p r}
    {a : DmStackGroupAction (G := G) M.X M.toBase}
    {hi : a.smul.vcomp r = (groupSchemeActionProjectionPseudofunctor G M).vcomp r}
    (K : TwoFiberProductActionPackage (M := M) (B := B) (C := C) p r q ψ a hi)
    (b : B.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
    (c : C.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e : q ≫ b ≅ c ≫ (universalPrestableCurve.{0} n).data.projection)
    (hb : ∀ V, (fib[b,V].prod' fib[s,V]).IsEquivalence)
    (hc : ∀ V, (fib[c,V].prod' (fib[q,V] ⋙ fib[s,V])).IsEquivalence)
    {D : StackInGroupoids.{0}} :
    let U := twoFibreProductStack p q
    let π : U.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{1,0} p q
    let W : StackOver (Spec (.of ℂ)) := ⟨U, π.vcomp M.toBase⟩
    ∀ (y : D.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
      (z : D.toSchPseudofunctor ⟶ (groupSchemeActionProduct G W).X.toSchPseudofunctor)
      (l : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor) (G := M.X.toSchPseudofunctor)) (y.vcomp π) ((z.vcomp K.projection.onProduct).vcomp a.smul))
      (h : (z.vcomp K.projection.onProduct).vcomp a.smul = (z.vcomp K.action.smul).vcomp π),
      (∀ V, fib[π,V].Faithful) →
      (∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (o : D.toSchPseudofunctor.obj V),
        let x := (fib[z,V].obj o).snd
        let v := fib[y,V].obj o
        let m := fib[a.smul,V].obj (fib[K.projection.onProduct,V].obj (fib[z,V].obj o))
        ∃ t : fib[p,V].obj v.fst ≅ fib[p,V].obj x.fst,
          (∀ i : fib[r,V].obj m = fib[r,V].obj x.fst,
            t.hom = fib[p,V].map (cellAt l.hom V o) ≫ cellAt ψ.hom V m ≫
              eqToHom i ≫ cellAt ψ.inv V x.fst) ∧
          ((fib[c,V].obj x.snd).val.section_.hom ≫
            (familyHom (T := V.as.unop) (cellAt e.inv V x.snd ≫ fib[b,V].map x.iso.inv)).left.hom) ≫
            (familyHom (T := V.as.unop) (fib[b,V].map t.inv)).left.hom =
          (fib[c,V].obj v.snd).val.section_.hom ≫
            (familyHom (T := V.as.unop) (cellAt e.inv V v.snd ≫ fib[b,V].map v.iso.inv)).left.hom) →
      ∃ β : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := D.toSchPseudofunctor) (G := U.toSchPseudofunctor)) y (z.vcomp K.action.smul),
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) β π = l ≪≫ eqToIso h := by
  intro U π W y z l h hπ ht
  refine faithfulPointCellLift (K := D) (U := U) (M := M.X) y (z ≫ K.action.smul) π
    (l ≪≫ eqToIso h) hπ ?_
  intro V o
  refine (ht V o).elim fun t h₀ => ?_
  refine (actionCurvePointLift K b s c e hb hc V.as.unop
    (fib[z,V].obj o) (fib[y,V].obj o) (cellAt l.hom V o) t h₀.1 h₀.2).exists.elim fun f hf => ?_
  refine ⟨f, hf.trans ?_⟩
  exact congrArg (cellAt l.hom V o ≫ ·) (eqToHom_strongTrans_app h V o).symm

end HodgeAtoms.Stack
