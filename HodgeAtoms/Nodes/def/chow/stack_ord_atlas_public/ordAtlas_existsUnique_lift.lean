module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas
import Mathlib.Analysis.RCLike.Basic

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Topology

namespace HodgeAtoms.Stack

universe u



/-- A codimension-one lift of a point of `U` to the reduced inverse image of the closure of `ξ`
is unique when it exists. -/
theorem ordAtlas_existsUnique_lift {X : StackInGroupoids.{u}} {ξ : StackPoints X}
    {U : Scheme.{u}} (p : StackInGroupoids.Hom (schemeStack U) X) (x : U)
    (hx : ∃ z : reducedClosedSubscheme (ordAtlasSupport ξ p),
      reducedClosedSubschemeι (ordAtlasSupport ξ p) z = x ∧ Order.coheight z = 1) :
    ∃! z : reducedClosedSubscheme (ordAtlasSupport ξ p),
      reducedClosedSubschemeι (ordAtlasSupport ξ p) z = x ∧ Order.coheight z = 1 := by
  rcases hx with ⟨z, hzx, hco⟩
  refine ⟨z, ⟨hzx, hco⟩, ?_⟩
  rintro z' ⟨hz'x, -⟩
  exact (reducedClosedSubschemeι (ordAtlasSupport ξ p)).isClosedEmbedding.injective
    (hz'x.trans hzx.symm)




end HodgeAtoms.Stack
