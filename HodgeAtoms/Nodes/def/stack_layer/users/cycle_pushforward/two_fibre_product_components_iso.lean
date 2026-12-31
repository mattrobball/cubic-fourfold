module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An isomorphism between objects of a 2-fibre product of stacks in groupoids from
isomorphisms of the components, when the second morphism induces a bijection on
automorphisms at the target component: the first isomorphism prescribes the second
component up to an automorphism, and bijectivity at the second component supplies the
adjusting automorphism. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.two_fibre_product_components_iso"]
theorem twoFibreProduct_exists_iso_of_components {X Y Z : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X Z) (g : StackInGroupoids.Hom Y Z)
    (T : Scheme.{u})
    (x x' : (twoFibreProductStack f g).toSchPseudofunctor.obj ⟨op T⟩)
    (e₁ : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g).app ⟨op T⟩).toFunctor.obj x ≅
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g).app ⟨op T⟩).toFunctor.obj x')
    (e₂ : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g).app ⟨op T⟩).toFunctor.obj x ≅
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g).app ⟨op T⟩).toFunctor.obj x')
    (hgaut : Function.Bijective
      (fun (γ : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g).app ⟨op T⟩).toFunctor.obj x' ⟶
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g).app ⟨op T⟩).toFunctor.obj x') =>
        (g.app ⟨op T⟩).toFunctor.map γ)) :
    ∃ e : x ≅ x',
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g).app ⟨op T⟩).toFunctor.mapIso e = e₁ := by
  let e₁' : x.fst ≅ x'.fst := e₁
  let e₂' : x.snd ≅ x'.snd := e₂
  obtain ⟨ε, hε⟩ := hgaut.2 (show (g.app ⟨op T⟩).toFunctor.obj x'.snd ⟶
      (g.app ⟨op T⟩).toFunctor.obj x'.snd from
    ((g.app ⟨op T⟩).toFunctor.mapIso e₂').inv ≫ x.iso.inv ≫
      (f.app ⟨op T⟩).toFunctor.map e₁'.hom ≫ x'.iso.hom)
  let ε' : x'.snd ⟶ x'.snd := ε
  have hε' : (g.app ⟨op T⟩).toFunctor.map ε' =
      ((g.app ⟨op T⟩).toFunctor.mapIso e₂').inv ≫ x.iso.inv ≫
        (f.app ⟨op T⟩).toFunctor.map e₁'.hom ≫ x'.iso.hom := by
    exact hε
  haveI : IsIso ε' := by
    have := Y.isGroupoid T
    infer_instance
  refine ⟨CategoricalPullback.mkIso e₁' (e₂'.trans (asIso ε')) ?_, ?_⟩
  · simp only [Iso.trans_hom, asIso_hom, Functor.map_comp, hε']
    simp only [← Functor.mapIso_hom]
    cat_disch
  · apply Iso.ext
    exact rfl

end HodgeAtoms.Stack
