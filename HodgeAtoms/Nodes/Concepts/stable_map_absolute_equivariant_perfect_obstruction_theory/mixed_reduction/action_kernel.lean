module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.action_point
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.section_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.action_section
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.invariant_classifier
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

open MarkedCurveSections

/-- Transport through the invariant classifier on an action overlap gives
a normalized cell which sends every section value to its translate.
The component formula also identifies the induced action on the universal curve. -/
theorem actionKernelClassifier {S : Scheme.{0}} (T : Grp (Over S)) (Y : Over S)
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
    {R : SchPseudofunctor.{0}} (u v : R ⟶ M.X.toSchPseudofunctor)
    (τ : R ⟶ (groupSchemeActionProduct T.X M).X.toSchPseudofunctor)
    (l : v ≅ τ ≫ a.smul)
    (hτ : τ.vcomp (groupSchemeActionProjectionPseudofunctor T.X M) = u) :
    ∃ t : v ≫ p ≅ u ≫ p, ∀ (W : Scheme.{0}),
    let V := LocallyDiscrete.mk (op W)
    let L := fun x => familyOf (T := W) (fib[d,V].obj (fib[p,V].obj x))
    ∀ (x : R.obj V),
    let z := fib[τ,V].obj x
    let i := fib[u,V].obj x
    let b := fib[v,V].obj x
    (∀ h : fib[r,V].obj (fib[a.smul,V].obj z) = fib[r,V].obj i,
      cellAt t.hom V x = fib[p,V].map (cellAt l.hom V x) ≫
        cellAt ψ.hom V (fib[a.smul,V].obj z) ≫ eqToHom h ≫ cellAt ψ.inv V i) ∧
    (∀ (h : b = i) (j : b = fib[a.smul,V].obj z), cellAt l.hom V x = eqToHom j →
      cellAt t.hom V x = eqToHom (congrArg fib[p,V].obj h)) ∧
    ((fib[d,V].prod' fib[s,V]).IsEquivalence →
    (fib[c,V].prod' (fib[q,V] ⋙ fib[s,V])).IsEquivalence →
    ∀ ev : ∀ x, (L x).space.left.obj ⟶ yoneda.obj Y.left,
      (∀ (x : M.X.toSchPseudofunctor.obj V) (u : C.toSchPseudofunctor.obj V)
        (j : fib[p,V].obj x ≅ fib[q,V].obj u),
        yoneda.map (fib[F,V].obj ⟨x, u, j⟩).down.as =
          (fib[c,V].obj u).val.section_.hom ≫
          (familyHom (T := W) (cellAt e.inv V u ≫ fib[d,V].map j.inv)).left.hom ≫ ev x) →
    ∀ (σ : yoneda.obj W ⟶ (L i).space.left.obj),
      σ ≫ (L i).space.hom.hom = 𝟙 _ →
      ∀ {k : W ⟶ S} (g : Over.mk k ⟶ T.X) (y : Over.mk k ⟶ Y),
        z.fst.down.as = g.left → σ ≫ ev i = yoneda.map y.left →
        σ ≫ (familyHom (T := W) (fib[d,V].map (cellAt t.inv V x))).left.hom ≫ ev b =
          yoneda.map (g • y).left) := by
  have hi' : (τ ≫ a.smul) ≫ r = u ≫ r := by
    change (τ.vcomp a.smul).vcomp r = u.vcomp r
    rw [strongTrans_vcomp_assoc, hi, ← strongTrans_vcomp_assoc, hτ]
  obtain ⟨t, ht⟩ := invariantClassifierTransport u v (τ ≫ a.smul) p r ψ l hi'
  refine ⟨t, fun W => ?_⟩
  intro V L x z i b
  have hc := ht V x
  refine ⟨hc.1, hc.2, ?_⟩
  intro hB hC ev he
  have hs : z.snd = i := congrArg (fun f : R ⟶ M.X.toSchPseudofunctor => fib[f,V].obj x) hτ
  have h : fib[r,V].obj (fib[a.smul,V].obj z) = fib[r,V].obj z.snd :=
    congrArg (fun f : StackInGroupoids.Hom (groupSchemeActionProduct T.X M).X B =>
      fib[f,V].obj z) hi
  have aux (i' : M.X.toSchPseudofunctor.obj V) (hs' : z.snd = i')
      (t' : fib[p,V].obj b ≅ fib[p,V].obj i')
      (ht' : ∀ j : fib[r,V].obj (fib[a.smul,V].obj z) = fib[r,V].obj i',
        t'.hom = fib[p,V].map (cellAt l.hom V x) ≫ cellAt ψ.hom V (fib[a.smul,V].obj z) ≫
          eqToHom j ≫ cellAt ψ.inv V i') :
      ∀ (σ : yoneda.obj W ⟶ (L i').space.left.obj), σ ≫ (L i').space.hom.hom = 𝟙 _ →
      ∀ {k : W ⟶ S} (g : Over.mk k ⟶ T.X) (y : Over.mk k ⟶ Y),
        z.fst.down.as = g.left → σ ≫ ev i' = yoneda.map y.left →
        σ ≫ (familyHom (T := W) (fib[d,V].map t'.inv)).left.hom ≫ ev b =
          yoneda.map (g • y).left := by
    subst i'
    exact actionSectionEvaluation T Y K F m d s c e W hB hC ev he z b
      ⟨cellAt l.hom V x, cellAt l.inv V x,
        congrArg (fun f => cellAt f V x) l.hom_inv_id,
        congrArg (fun f => cellAt f V x) l.inv_hom_id⟩ t' h (ht' h)
  exact aux i hs ⟨cellAt t.hom V x, cellAt t.inv V x,
        congrArg (fun f => cellAt f V x) t.hom_inv_id,
        congrArg (fun f => cellAt f V x) t.inv_hom_id⟩ hc.1

end HodgeAtoms.Stack
