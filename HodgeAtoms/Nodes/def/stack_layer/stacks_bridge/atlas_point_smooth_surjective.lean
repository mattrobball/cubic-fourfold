module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothLocalMorphismRelative
public import StacksFrontier.CategoryTheory.TwoYoneda.Basic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_fibre
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_space_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_smooth_surjective
import StacksFrontier.AlgebraicGeometry.Stacks.PointsWithinOpenSubstack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Let `A` be a smooth atlas of the algebraic stack `𝒳` with `A.U` in `B`, and suppose `B` also
contains an atlas scheme and an étale presentation of its self-overlap (`hA`). Any 1-morphism
`f₀` from the category of `A.U` (over `S` through the atlas structure map) to the restriction
`toCatFiberedInGroupoids B S hS 𝒳` whose value at the identity of `A.U` is isomorphic to the
object given by `A.map` at the identity, and which is representable by algebraic spaces, is
surjective and smooth: every algebraic space representing its base change along a scheme-valued
point of the target has surjective and smooth structure map. -/
@[blueprint "def.stack_layer.stacks_bridge.atlas_point_smooth_surjective"]
theorem hasRelativeProperty_atlasPoint
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A' : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R' : SpaceRep A'.map A'.map)
      (π' : EtalePresentation R'.space), B.Contains A'.U ∧ B.Contains π'.U)
    (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (hAU : B.Contains A.U)
    (f₀ : (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
          (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))).val ⥤ᵇ
        (toCatFiberedInGroupoids B S hS 𝒳).val)
    (hf₀ : Nonempty ((Stacks.CategoryTheory.Functor.twoYonedaEvaluation (toCatFiberedInGroupoids B S hS 𝒳).val.p
        (Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A))).obj f₀ ≅
      ⟨toCatFiberedInGroupoidsObj B S hS
          (⟨⟨Stacks.AlgebraicGeometry.siteObject B S hS hAU (𝒳.atlasStr A), (A.map.app (.mk (op A.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩, rfl⟩ :
            ToBigFppfObj B S hS 𝒳),
        toCatFiberedInGroupoids_p_obj B S hS _⟩))
    (hrep : Stacks.AlgebraicGeometry.Stack.IsRepresentableByAlgebraicSpaces B S hS f₀) :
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
  constructor
  · refine Stacks.AlgebraicGeometry.Stack.hasRelativeProperty_of_exists_representing B S hS _ _ hrep
      (fun V y hy => ?_)
    obtain ⟨t, ht⟩ := exists_spaceRep_equivalenceOver_atlasPoint B S hS 𝒳 A hAU f₀ hf₀ V y hy
    obtain ⟨R, hR⟩ := A.isSurjective.2.2 V.left.obj t
    obtain ⟨π, hπ⟩ :=
      exists_etalePresentation_contains_atlasPoint B 𝒳 hA A hAU V.left.property t R
    have hG := isAlgebraicSpace_spaceRestriction B V.left.obj V.left.property R.space
      R.isAlgebraicSpace R.toBase π hπ
    exact ⟨_, hG, ht R, surjectiveMorphismProperty_spaceRestriction B S hS V R.space
      R.isAlgebraicSpace R.toBase hR π hπ hG⟩
  · refine Stacks.AlgebraicGeometry.Stack.hasRelativeProperty_of_exists_representing B S hS _ _ hrep
      (fun V y hy => ?_)
    obtain ⟨t, ht⟩ := exists_spaceRep_equivalenceOver_atlasPoint B S hS 𝒳 A hAU f₀ hf₀ V y hy
    obtain ⟨R, hR⟩ := A.isSmooth.2.2 V.left.obj t
    obtain ⟨π, hπ⟩ :=
      exists_etalePresentation_contains_atlasPoint B 𝒳 hA A hAU V.left.property t R
    have hG := isAlgebraicSpace_spaceRestriction B V.left.obj V.left.property R.space
      R.isAlgebraicSpace R.toBase π hπ
    exact ⟨_, hG, ht R, smoothMorphismProperty_spaceRestriction B S hS V R.space
      R.isAlgebraicSpace R.toBase hR π hπ hG⟩

end HodgeAtoms.Stack.StacksBridge
