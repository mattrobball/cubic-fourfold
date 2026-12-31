module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_dm_isom_scheme_finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_rigidity_unramified
import Mathlib.CategoryTheory.Elementwise

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The finite unramified relative isomorphism scheme on the slice, with
a parametrization of its points compatible with arbitrary restrictions. -/
theorem exists_finite_unramified_isom_over {k : Type u} [Field k]
    {Z : StackOver (Spec (CommRingCat.of k))}
    (hDM : IsDeligneMumford Z.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    (V : Over (Spec (CommRingCat.of k)))
    (a b : StackInGroupoids.Hom (schemeStack V.left) Z.X)
    (hab : Z.str ((a.app ⟨op V.left⟩).toFunctor.obj (mapObj (𝟙 V.left))) =
      Z.str ((b.app ⟨op V.left⟩).toFunctor.obj (mapObj (𝟙 V.left)))) :
    let F := isomPointwise a b
    ∃ (I : Over (Spec (CommRingCat.of k))) (p : I ⟶ V)
      (r : ∀ (W : Over (Spec (CommRingCat.of k))) (z : F.obj (op W.left)),
        z.1 ≫ V.hom = W.hom → (W ⟶ I)),
      IsFinite p.left ∧ FormallyUnramified p.left ∧
      (∀ W z h, (r W z h ≫ p).left = z.1) ∧
      (∀ W z y h h', r W z h = r W y h' → z = y) ∧
      (∀ W (x : W ⟶ I), ∃ z h, r W z h = x) ∧
      ∀ {W W' : Over (Spec (CommRingCat.of k))} (f : W' ⟶ W) z h h',
        f ≫ r W z h = r W' (F.map f.left.op z) h' := by
  obtain ⟨J, q, hq, e, he⟩ := exists_finite_isomScheme hDM hSep V.left a b hab
  have hu := EquivariantFixedComponentData.formallyUnramified_of_finite_isomPointwise
    (Z := Z) hDM V.left a b J q e he
  let I := Over.mk (q ≫ V.hom)
  let p : I ⟶ V := Over.homMk q rfl
  let F := isomPointwise a b
  have hf (W : Scheme.{u}) (x : W ⟶ J) : (e.hom.app (op W) x).1 = x ≫ q :=
    (isomPointwiseToBase_app a b (op W) _).symm.trans
      (congrArg (fun m : yoneda.obj J ⟶ yoneda.obj V.left => m.app (op W) x) he)
  have hg (W : Scheme.{u}) (z : F.obj (op W)) : e.inv.app (op W) z ≫ q = z.1 :=
    (hf W _).symm.trans (congrArg Sigma.fst ((e.app (op W)).inv_hom_id_apply z))
  let r (W : Over (Spec (CommRingCat.of k))) (z : F.obj (op W.left))
      (h : z.1 ≫ V.hom = W.hom) : W ⟶ I :=
    Over.homMk (e.inv.app (op W.left) z)
      ((Category.assoc _ q V.hom).symm.trans ((congrArg (· ≫ V.hom) (hg _ z)).trans h))
  refine ⟨I, p, r, hq, hu, fun W z _ => hg _ z, ?_, ?_, ?_⟩
  · intro W z y hz hy h
    exact (e.app (op W.left)).toEquiv.symm.injective
      (congrArg (fun x : W ⟶ I => x.left) h)
  · intro W x
    refine ⟨e.hom.app (op W.left) x.left, ?_, ?_⟩
    · rw [hf, Category.assoc]
      exact Over.w x
    · apply Over.OverMorphism.ext
      exact (e.app (op W.left)).hom_inv_id_apply x.left
  · intro W W' f z h h'
    apply Over.OverMorphism.ext
    exact (e.inv.naturality_apply f.left.op z).symm

end HodgeAtoms.Stack
