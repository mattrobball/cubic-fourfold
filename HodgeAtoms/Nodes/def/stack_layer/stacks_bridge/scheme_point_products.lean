module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RepresentableDiagonal
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_stack
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_presentation
import StacksFrontier.AlgebraicGeometry.Stacks.FlatPresentationRepresentableDiagonal
import StacksFrontier.AlgebraicGeometry.Stacks.DiagonalCriteriaDiagonalToProducts
import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicSpaceStack
import StacksFrontier.AlgebraicGeometry.Spaces.SmoothFlat
import StacksFrontier.AlgebraicGeometry.Spaces.FiniteTypeProperties

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Suppose the algebraic stack `𝒳` has a smooth atlas `A` whose scheme lies in `B`, and an étale
presentation, whose scheme also lies in `B`, of an algebraic space representing `A ×_𝒳 A`. Then for
any two schemes `U`, `V` of `B` over `S` and 1-morphisms from their categories to the restriction
`toCatFiberedInGroupoids B S hS 𝒳`, the 2-fibre product `U ×_𝒳 V` is represented by an algebraic
space over `S` on `B` (condition (4) of Stacks 045G). -/
@[blueprint "def.stack_layer.stacks_bridge.scheme_point_products"]
theorem hasAlgebraicSpaceSchemePointProducts_toCatFiberedInGroupoids
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U) :
    Stacks.AlgebraicGeometry.Stack.HasAlgebraicSpaceSchemePointProducts B S hS
      (toCatFiberedInGroupoids B S hS 𝒳) := by
  obtain ⟨A, R, π, hAU, hπU⟩ := id hA
  obtain ⟨f₀, hrep, hsurj, hsm⟩ := exists_atlasPresentation B S hS 𝒳 h𝒳 hA A hAU
  refine Stacks.AlgebraicGeometry.Stack.hasAlgebraicSpaceSchemePointProducts_of_hasRepresentableDiagonal
    B S hS _ ?_
  exact Stacks.AlgebraicGeometry.Stack.hasRepresentableDiagonal_of_flatPresentation.{u, u, u} B S hS
    (Bicategory.InducedBicategory.mkHom f₀) (isStack_toCatFiberedInGroupoids B S hS 𝒳)
    (Stacks.AlgebraicGeometry.Stack.isRepresentableByAlgebraicSpace_schemeFibredCategory B S hS _)
    hrep hsurj
    (fun V y hy F hF e => Stacks.AlgebraicGeometry.Space.isFlat_of_isSmooth B S hS _
      (hsm V y hy F hF e))
    (fun V y hy F hF e => Stacks.AlgebraicGeometry.Space.isLocallyOfFinitePresentation_of_isSmooth B S hS
      (hsm V y hy F hF e))

end HodgeAtoms.Stack.StacksBridge
