module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosed
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_separated
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_universally_closed
import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- Let `F` be a TauCeti algebraic space over the scheme of an object `U` of the big fppf site of
`S` (through `q : F ⟶ h_U`), with an étale presentation whose scheme lies in `B`, and suppose the
restriction of `F` to the big fppf site of `U` is an algebraic space. Then `q` is proper
(`IsProperHom`) exactly when the structure map of the restriction to `U`, read as a morphism of
algebraic spaces over `S`, is proper in the sense of StacksFrontier. -/
@[blueprint "def.stack_layer.stacks_bridge.space_restriction_proper"]
theorem isProperHom_iff_isProper_spaceRestriction (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS) (F : SchemePresheaf.{u})
    (hF : Spaces.IsAlgebraicSpace F) (q : F ⟶ yoneda.obj U.left.obj)
    (π : EtalePresentation F) (hπ : B.Contains π.U)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property
      (spaceRestriction B U.left.obj U.left.property F q).toFunctor) :
    IsProperHom q ↔
      Stacks.AlgebraicGeometry.Space.IsProper B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨_, hG⟩)).hom := by
  have hsep := isSeparatedHom_iff_isSeparated_spaceRestriction B S hS U F hF q π hπ hG
  have hft := isFiniteType_iff_isFiniteType_spaceRestriction B S hS U F hF q π hπ hG
  rw [isProperHom_iff]
  constructor
  · rintro ⟨hs, ⟨hqc, hlft⟩, huc⟩
    exact ⟨hsep.1 hs, hft.1 ⟨hqc, hlft⟩,
      (isUniversallyClosedHom_iff_universallyClosed_spaceRestriction B S hS U F hF q π hπ hG
        hs hqc hlft).1 huc⟩
  · rintro ⟨hs, hfin, huc⟩
    have hs' := hsep.2 hs
    obtain ⟨hqc', hlft'⟩ := hft.2 hfin
    exact ⟨hs', ⟨hqc', hlft'⟩,
      (isUniversallyClosedHom_iff_universallyClosed_spaceRestriction B S hS U F hF q π hπ hG
        hs' hqc' hlft').2 huc⟩

end HodgeAtoms.Stack.StacksBridge
