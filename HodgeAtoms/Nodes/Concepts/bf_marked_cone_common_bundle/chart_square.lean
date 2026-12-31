module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.def.stack_layer.flat_stack_hom_descent
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Pasting

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.Stack.twoFiberProduct (fst snd lift liftCompFst)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Base changing a map over X along a chart acts on the first component of
the fibre product and preserves its comparison isomorphism. -/
theorem isTwoCartesian_bundleChartMap {V W X T : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom V X) (q : StackInGroupoids.Hom W X)
    (f : StackInGroupoids.Hom V W) (h : f.vcomp q = p)
    (t : StackInGroupoids.Hom T X) :
    ∃ k : StackInGroupoids.Hom (StackInGroupoids.twoFiberProduct p t)
        (StackInGroupoids.twoFiberProduct q t),
      IsTwoCartesian (A := StackInGroupoids.twoFiberProduct p t)
        (C := StackInGroupoids.twoFiberProduct q t) (fst.{u + 1, u} p t) k f (fst.{u + 1, u} q t) ∧
      ∀ (b : Scheme.{u}ᵒᵖ) (z : CategoricalPullback (p.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
        (k.app ⟨b⟩).toFunctor.obj z =
          (⟨(f.app ⟨b⟩).toFunctor.obj z.fst, z.snd,
            eqToIso (congrArg (fun g : StackInGroupoids.Hom V X =>
              (g.app ⟨b⟩).toFunctor.obj z.fst) h) ≪≫ z.iso⟩ :
            CategoricalPullback (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor) := by
  subst p
  let a := fst.{u + 1, u} (f.vcomp q) t
  let c := snd.{u + 1, u} (f.vcomp q) t
  let e := (α_ a f q) ≪≫ TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (f.vcomp q) t
  let k := lift.{u + 1, u} q t (a ≫ f) c e
  refine ⟨k, ?_, fun b z => ?_⟩
  · let w := (liftCompFst.{u + 1, u} q t (a ≫ f) c e).symm
    refine isTwoCartesian_of_lift_isEquivalence
      (A := StackInGroupoids.twoFiberProduct (f.vcomp q) t)
      (C := StackInGroupoids.twoFiberProduct q t) a k f (fst.{u + 1, u} q t) w (fun b => ?_)
    let E := CategoricalPullback.pullbackRightPullbackFstEquiv
      (q.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor (f.app ⟨b⟩).toFunctor
    let D := ((lift.{u + 1, u} f (fst.{u + 1, u} q t) a k w).app ⟨b⟩).toFunctor
    have i : E.inverse ≅ D := by
      refine NatIso.ofComponents (fun z => CategoricalPullback.mkIso (Iso.refl _)
        (CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_) ?_) ?_
      · change (q.app ⟨b⟩).toFunctor.map (𝟙 _) ≫ (𝟙 _ ≫ z.iso.hom) =
          z.iso.hom ≫ (t.app ⟨b⟩).toFunctor.map (𝟙 _)
        rw [(q.app ⟨b⟩).toFunctor.map_id, (t.app ⟨b⟩).toFunctor.map_id,
          Category.id_comp, Category.id_comp, Category.comp_id]
      · exact congrArg (fun g => g ≫ 𝟙 _) ((f.app ⟨b⟩).toFunctor.map_id z.fst)
      · intro x y g
        exact CategoricalPullback.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          (CategoricalPullback.hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)
            ((Category.comp_id _).trans (Category.id_comp _).symm))
    exact (Functor.isEquivalence_iff_of_iso i).mp E.isEquivalence_inverse
  · rfl

end HodgeAtoms.Stack
