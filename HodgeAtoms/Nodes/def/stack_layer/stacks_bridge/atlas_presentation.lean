module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_representable
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_smooth_surjective
import StacksFrontier.CategoryTheory.TwoYoneda.RepresentedPoint
import StacksFrontier.CategoryTheory.TwoYoneda.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Suppose `B` contains the scheme of some smooth atlas `A'` of `𝒳` and an étale presentation of
the atlas self-overlap `A' ×_𝒳 A'`. Then any smooth atlas `A` of `𝒳` whose scheme lies in `B` gives a smooth, surjective 1-morphism,
representable by algebraic spaces, from the stack of `A.U` (over `S` through the atlas structure
map) to the restriction `toCatFiberedInGroupoids B S hS 𝒳` of `𝒳` to `B`. -/
@[blueprint "def.stack_layer.stacks_bridge.atlas_presentation"]
theorem exists_atlasPresentation
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A' : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R' : SpaceRep A'.map A'.map)
      (π' : EtalePresentation R'.space), B.Contains A'.U ∧ B.Contains π'.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U) :
    ∃ (f₀ : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
          (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))).val ⥤ᵇ
        (toCatFiberedInGroupoids B S hS 𝒳).val)
      (hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS f₀),
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u} B S hS
          (Stacks.AlgebraicGeometry.Space.surjectiveMorphismProperty B S hS)
          (Bicategory.InducedBicategory.mkHom f₀ :
            Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
              (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) ⟶ toCatFiberedInGroupoids B S hS 𝒳)
          hrep ∧
      Stacks.AlgebraicGeometry.Stack.HasRelativeProperty.{u, u, u + 1, u} B S hS
          (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B S hS)
          (Bicategory.InducedBicategory.mkHom f₀ :
            Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
              (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)) ⟶ toCatFiberedInGroupoids B S hS 𝒳)
          hrep := by
  let 𝒳B := toCatFiberedInGroupoids B S hS 𝒳
  let U := Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A)
  let x : 𝒳B.val.p.Fiber U :=
    ⟨toCatFiberedInGroupoidsObj B S hS (⟨⟨U, (A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ : ToBigFppfObj B S hS 𝒳),
      toCatFiberedInGroupoids_p_obj B S hS _⟩
  let f₀ := Stacks.CategoryTheory.Functor.TwoYoneda.liftBased 𝒳B.val.p 𝒳B.isFiberedInGroupoids U x
  have hf₀ := Stacks.CategoryTheory.Functor.TwoYoneda.liftBasedEvaluationIso 𝒳B.val.p 𝒳B.isFiberedInGroupoids U x
  have hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS f₀ :=
    isRepresentableByAlgebraicSpaces_atlasPoint B S hS 𝒳 hA A hAU f₀ ⟨hf₀⟩
  exact ⟨f₀, hrep, hasRelativeProperty_atlasPoint B S hS 𝒳 h𝒳 hA A hAU f₀ ⟨hf₀⟩ hrep⟩

end HodgeAtoms.Stack.StacksBridge
