module

public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- A functor into `ToBigFppfObj B S hS 𝒳` is, by the definition of
`toCatFiberedInGroupoids`, strictly a functor into its total category: it lies over
`P ⋙ toBigFppfProj B S hS 𝒳` for the structure functor of the total category, reading
its objects back through `toCatFiberedInGroupoidsToObj` returns the original objects, and
indeed the composite functor equals `P`. -/
theorem exists_toCatFiberedInGroupoidsFunctor_obj_eq.{v, w}
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (𝒳 : StackOver S)
    {A : Type v} [Category.{w, v} A] (P : A ⥤ ToBigFppfObj B S hS 𝒳) :
    ∃ y : A ⥤ (toCatFiberedInGroupoids B S hS 𝒳).val.obj,
      y ⋙ (toCatFiberedInGroupoids B S hS 𝒳).val.p =
        P ⋙ toBigFppfProj B S hS 𝒳 ∧
      (∀ a, (toCatFiberedInGroupoidsToObj B S hS 𝒳).obj (y.obj a) = P.obj a) ∧
      y ⋙ toCatFiberedInGroupoidsToObj B S hS 𝒳 = P :=
  ⟨P, rfl, fun _ => rfl, rfl⟩

end HodgeAtoms.Stack.StacksBridge
