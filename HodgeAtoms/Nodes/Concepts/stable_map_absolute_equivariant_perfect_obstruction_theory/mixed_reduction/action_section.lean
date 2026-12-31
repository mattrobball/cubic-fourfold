module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.action_point
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.section_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

open MarkedCurveSections

/-- Evaluation of any section is equivariant for the change of
classifier induced by the action on the universal curve. -/
theorem actionSectionEvaluation {S : Scheme.{0}} (T : Grp (Over S)) (Y : Over S)
    [ModObj T.X Y] {M : StackOver S} {B C : StackInGroupoids.{0}}
    {p r : StackInGroupoids.Hom M.X B} {q : StackInGroupoids.Hom C B}
    {ψ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := M.X.toSchPseudofunctor) (G := B.toSchPseudofunctor)) p r}
    {a : DmStackGroupAction (G := T.X) M.X M.toBase}
    {hi : a.smul.vcomp r = (groupSchemeActionProjectionPseudofunctor T.X M).vcomp r}
    (K : TwoFiberProductActionPackage (M := M) (B := B) (C := C) p r q ψ a hi)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.left))
    (m : EquivariantDmStackMorphism (twoFibreProductStack p q) (schemeStack Y.left)
      ((TauCeti.Stack.twoFiberProduct.fst p q).vcomp M.toBase)
      (schemeStackMap Y.hom) F K.action (schemeTargetAction T Y).choose)
    {n : ℕ} (d : B.toSchPseudofunctor ⟶ markedCurveStack.{0} n)
    (s : StackInGroupoids.Hom B (schemeStack S))
    (c : C.toSchPseudofunctor ⟶ (universalPrestableCurve.{0} n).data.curve)
    (e : q ≫ d ≅ c ≫ (universalPrestableCurve.{0} n).data.projection)
    (W : Scheme.{0}) :
    let V := LocallyDiscrete.mk (op W)
    let L := fun x => familyOf (T := W) (fib[d,V].obj (fib[p,V].obj x))
    (fib[d,V].prod' fib[s,V]).IsEquivalence →
    (fib[c,V].prod' (fib[q,V] ⋙ fib[s,V])).IsEquivalence →
    ∀ ev : ∀ x, (L x).space.left.obj ⟶ yoneda.obj Y.left,
      (∀ (x : M.X.toSchPseudofunctor.obj V) (u : C.toSchPseudofunctor.obj V)
        (j : fib[p,V].obj x ≅ fib[q,V].obj u),
        yoneda.map (fib[F,V].obj ⟨x, u, j⟩).down.as =
          (fib[c,V].obj u).val.section_.hom ≫
          (familyHom (T := W) (cellAt e.inv V u ≫ fib[d,V].map j.inv)).left.hom ≫ ev x) →
    ∀ (z : (groupSchemeActionProduct T.X M).X.toSchPseudofunctor.obj V)
      (b : M.X.toSchPseudofunctor.obj V) (l : b ≅ fib[a.smul,V].obj z)
      (t : fib[p,V].obj b ≅ fib[p,V].obj z.snd)
      (h : fib[r,V].obj (fib[a.smul,V].obj z) = fib[r,V].obj z.snd),
      t.hom = fib[p,V].map l.hom ≫ cellAt ψ.hom V (fib[a.smul,V].obj z) ≫
        eqToHom h ≫ cellAt ψ.inv V z.snd →
      ∀ (σ : yoneda.obj W ⟶ (L z.snd).space.left.obj),
      σ ≫ (L z.snd).space.hom.hom = 𝟙 _ →
      ∀ {k : W ⟶ S} (g : Over.mk k ⟶ T.X) (y : Over.mk k ⟶ Y),
        z.fst.down.as = g.left → σ ≫ ev z.snd = yoneda.map y.left →
        σ ≫ (familyHom (T := W) (fib[d,V].map t.inv)).left.hom ≫ ev b =
          yoneda.map (g • y).left := by
  intro V L hB hC ev he z b l t h ht σ hσ k g y hg hy
  obtain ⟨u, j, hj⟩ := chartSectionPoint d s c q e W hB hC (fib[p,V].obj z.snd) σ hσ
  have hv : (fib[F,V].obj ⟨z.snd,u,j⟩).down.as = y.left := by
    apply yoneda.map_injective
    rw [he, ← Category.assoc, hj, hy]
  have hu := actionPointEvaluation T Y K F m W z b l u j (t ≪≫ j) h (by
    rw [Iso.trans_hom, ht]
    simp only [Category.assoc]
    rfl) g y hg hv
  rw [← hu, he, Iso.trans_inv, CategoryTheory.Functor.map_comp, ← Category.assoc
    (cellAt e.inv V u), familyHom_comp_left_hom, Category.assoc, ← hj, Category.assoc]

end HodgeAtoms.Stack
