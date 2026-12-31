module

public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
import all HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- Unfolding equation for `toAlgebraicStack`: it is `toCatFiberedInGroupoids B S hS 𝒳` together
with the proof `isAlgebraicStack_toCatFiberedInGroupoids` of its algebraicity. -/
theorem toAlgebraicStack_eq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA =
      ⟨toCatFiberedInGroupoids B S hS 𝒳,
        isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩ := by
  rfl

/-- Unfolding equation for `(toAlgebraicStackMap ... p).hom`: it is heterogeneously equal to
`toCatFiberedInGroupoidsMap B S hS p`. -/
theorem toAlgebraicStackMap_hom_heq
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (p : StackOver.Hom 𝒳 𝒴) :
    HEq (toAlgebraicStackMap.{u, w} B S hS h𝒳 hAX h𝒴 hAY p).hom
      (toCatFiberedInGroupoidsMap B S hS p) := by
  rfl

end HodgeAtoms.Stack.StacksBridge
