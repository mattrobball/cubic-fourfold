module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_stack
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.scheme_point_products
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_presentation
import StacksFrontier.AlgebraicGeometry.Stacks.DiagonalCriteriaProductsToDiagonal
import StacksFrontier.CategoryTheory.Sites.Stack.StackBridge

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u w

/-- A `StackOver S` whose underlying `StackInGroupoids` is an algebraic stack with a smooth atlas
contained in `B` restricts to a `StacksFrontier` algebraic stack over `BigFppfOver B S hS`. -/
@[blueprint "def.stack_layer.stacks_bridge.is_algebraic"]
theorem isAlgebraicStack_toCatFiberedInGroupoids
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    Stacks.AlgebraicGeometry.Stack.IsAlgebraicStack.{u, w} B S hS
      (toCatFiberedInGroupoids B S hS 𝒳).val := by
  have hst := isStack_toCatFiberedInGroupoids B S hS 𝒳
  refine ⟨(toCatFiberedInGroupoids B S hS 𝒳).property,
    ⟨hst, hst.isStackInGroupoids (toCatFiberedInGroupoids B S hS 𝒳).property⟩, ?_, ?_⟩
  · -- the diagonal: Stacks 045G, (4) ⇒ (1), from the scheme-point products
    exact Stacks.AlgebraicGeometry.Stack.hasRepresentableDiagonal_of_hasAlgebraicSpaceSchemePointProducts
      B S hS _ (hasAlgebraicSpaceSchemePointProducts_toCatFiberedInGroupoids B S hS 𝒳 h𝒳 hA)
  · -- the presentation: the atlas `A` of `hA`, restricted to `B`
    obtain ⟨A, R, π, hAU, hπU⟩ := id hA
    obtain ⟨f₀, hrep, hsurj, hsm⟩ := exists_atlasPresentation B S hS 𝒳 h𝒳 hA A hAU
    exact ⟨Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A), f₀, hrep,
      fun V y hy F hF e => ⟨hsurj V y hy F hF e, hsm V y hy F hF e⟩⟩

/-- Bundle `toCatFiberedInGroupoids B S hS 𝒳` as an object of
`AlgebraicGeometry.Stack.AlgebraicStacks B S hS`. -/
noncomputable def toAlgebraicStack
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, w} B S hS :=
  ⟨toCatFiberedInGroupoids B S hS 𝒳,
    isAlgebraicStack_toCatFiberedInGroupoids.{u, w} B S hS 𝒳 h𝒳 hA⟩

/-- The underlying category fibred in groupoids of `toAlgebraicStack` is
`toCatFiberedInGroupoids B S hS 𝒳`. -/
theorem toAlgebraicStack_val
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hA).val =
      toCatFiberedInGroupoids B S hS 𝒳 := by
  simp only [toAlgebraicStack]

/-- The 1-morphism in `AlgebraicStacks B S hS` induced by `p : StackOver.Hom 𝒳 𝒴`. -/
noncomputable def toAlgebraicStackMap
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (p : StackOver.Hom 𝒳 𝒴) :
    toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX ⟶
      toAlgebraicStack.{u, w} B S hS 𝒴 h𝒴 hAY :=
  Bicategory.InducedBicategory.mkHom (toCatFiberedInGroupoidsMap B S hS p)

/-- `toAlgebraicStackMap` preserves identity morphisms strictly. -/
theorem toAlgebraicStackMap_id
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    toAlgebraicStackMap.{u, w} B S hS h𝒳 hAX h𝒳 hAX
        (𝟙 (StackOver.toOver 𝒳) : StackOver.Hom 𝒳 𝒳) =
      𝟙 (toAlgebraicStack.{u, w} B S hS 𝒳 h𝒳 hAX) := by
  apply Bicategory.InducedBicategory.hom_ext
  exact toCatFiberedInGroupoidsMap_id B S hS 𝒳

/-- `toAlgebraicStackMap` preserves composition strictly. -/
theorem toAlgebraicStackMap_comp
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 𝒵 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hAX : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (h𝒴 : IsAlgebraicStack 𝒴.X)
    (hAY : ∃ (A : SmoothAtlas 𝒴.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (h𝒵 : IsAlgebraicStack 𝒵.X)
    (hAZ : ∃ (A : SmoothAtlas 𝒵.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (p : StackOver.Hom 𝒳 𝒴) (q : StackOver.Hom 𝒴 𝒵) :
    toAlgebraicStackMap.{u, w} B S hS h𝒳 hAX h𝒵 hAZ
        (CategoryStruct.comp (X := StackOver.toOver 𝒳) (Y := StackOver.toOver 𝒴)
          (Z := StackOver.toOver 𝒵) p q) =
      toAlgebraicStackMap.{u, w} B S hS h𝒳 hAX h𝒴 hAY p ≫
        toAlgebraicStackMap.{u, w} B S hS h𝒴 hAY h𝒵 hAZ q := by
  apply Bicategory.InducedBicategory.hom_ext
  exact toCatFiberedInGroupoidsMap_comp B S hS p q

end HodgeAtoms.Stack.StacksBridge
