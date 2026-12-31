module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Objectwise agreement and equality after a fibrewise faithful map
determine a strong transformation, including its naturality isomorphisms. -/
theorem bigJFixed_faithful_eq {X Y B : StackInGroupoids.{0}}
    (f g : StackInGroupoids.Hom X Y) (p : StackInGroupoids.Hom Y B)
    (hp : ∀ T, (p.app T).toFunctor.Faithful) (e : f.vcomp p = g.vcomp p)
    (h : ∀ T x, (f.app T).toFunctor.obj x = (g.app T).toFunctor.obj x) : f = g := by
  have app : f.app = g.app := by
    funext T
    apply Cat.ext
    refine CategoryTheory.Functor.ext (h T) ?_
    intro x y a
    have := hp T
    apply (p.app T).toFunctor.map_injective
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    exact Functor.congr_hom (congrArg (fun k : StackInGroupoids.Hom X B =>
      (k.app T).toFunctor) e) a
  have hn : ∀ {T U} (u : T ⟶ U) (x : X.toSchPseudofunctor.obj T),
      HEq (((f.vcomp p).naturality u).hom.toNatTrans.app x)
        (((g.vcomp p).naturality u).hom.toNatTrans.app x) := by
    intro T U u x
    rw [e]
  clear h e
  cases f with | mk F a _ _ _ =>
  cases g with | mk G b _ _ _ =>
  change F = G at app
  subst G
  refine cat_strongTrans_ext (fun _ => rfl) ?_
  intro T U u x
  have ht := eq_of_heq (hn u x)
  have := hp U
  apply heq_of_eq
  apply (p.app U).toFunctor.map_injective
  change (𝟙 _ ≫ (p.app U).toFunctor.map ((a u).hom.toNatTrans.app x) ≫
      𝟙 _ ≫ (p.naturality u).hom.toNatTrans.app ((F T).toFunctor.obj x) ≫ 𝟙 _) =
    (𝟙 _ ≫ (p.app U).toFunctor.map ((b u).hom.toNatTrans.app x) ≫
      𝟙 _ ≫ (p.naturality u).hom.toNatTrans.app ((F T).toFunctor.obj x) ≫ 𝟙 _) at ht
  simp only [Category.id_comp, Category.comp_id] at ht
  exact (cancel_mono _).mp ht

end HodgeAtoms.Stack
