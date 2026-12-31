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
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- A section carried by the invariant classifier lifts to the point of
the universal curve obtained by the given postcomposition action. -/
theorem actionCurvePointLift {n : ℕ} {B C : StackInGroupoids.{0}}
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
    (T : Scheme.{0}) :
    let V := LocallyDiscrete.mk (op T)
    let U := twoFibreProductStack p q
    let pt := fun x : U.toSchPseudofunctor.obj V =>
      (fib[c,V].obj x.snd).val.section_.hom ≫
        (familyHom (T := T) (cellAt e.inv V x.snd ≫ fib[b,V].map x.iso.inv)).left.hom
    let W : StackOver (Spec (.of ℂ)) :=
      ⟨U, (TauCeti.Stack.twoFiberProduct.fst p q).vcomp M.toBase⟩
    ∀ (z : (groupSchemeActionProduct G W).X.toSchPseudofunctor.obj V)
      (y : U.toSchPseudofunctor.obj V),
      let x := z.snd
      let v := fib[K.action.smul,V].obj z
      let m := fib[a.smul,V].obj (fib[K.projection.onProduct,V].obj z)
      ∀ (l : y.fst ⟶ m) (t : fib[p,V].obj y.fst ≅ fib[p,V].obj x.fst),
      (∀ h : fib[r,V].obj m = fib[r,V].obj x.fst,
        t.hom = fib[p,V].map l ≫ cellAt ψ.hom V m ≫ eqToHom h ≫ cellAt ψ.inv V x.fst) →
      pt x ≫ (familyHom (T := T) (fib[b,V].map t.inv)).left.hom = pt y →
      ∃! f : y ⟶ v, f.fst = l ≫ eqToHom (K.smul_fst_coord V z).symm := by
  intro V U pt W z y x v m l t ht hs
  let i := K.smul_fst_coord V z
  let d := K.smul_snd_coord V z
  obtain ⟨h, he⟩ := K.smul_iso V z
  let j := t ≪≫ x.iso
  let y' : U.toSchPseudofunctor.obj V := ⟨y.fst, x.snd, j⟩
  have hy : pt y' = pt y := by
    refine Eq.trans ?_ hs
    dsimp only [pt, y', j]
    rw [Iso.trans_inv, CategoryTheory.Functor.map_comp, ← Category.assoc (cellAt e.inv V x.snd),
      familyHom_comp_left_hom, Category.assoc]
  have hj : fib[p,V].map (l ≫ eqToHom i.symm) ≫ v.iso.hom =
      j.hom ≫ fib[q,V].map (eqToHom d.symm) := by
    have h' : j.hom = fib[p,V].map l ≫ cellAt ψ.hom V m ≫ eqToHom h ≫
        cellAt ψ.inv V x.fst ≫ x.iso.hom := by
      rw [show j.hom = t.hom ≫ x.iso.hom from rfl, ht h]
      simp only [Category.assoc]
    rw [CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map, h', ← he]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  refine mixedChartPointLift p q b s c e hb hc T y v _ ?_
  exact (congrArg (· ≫ _) hy.symm).trans (curveSection_transport b c q e T j v.iso
    (fib[p,V].map (l ≫ eqToHom i.symm)) (eqToHom d.symm) hj)

end HodgeAtoms.Stack
