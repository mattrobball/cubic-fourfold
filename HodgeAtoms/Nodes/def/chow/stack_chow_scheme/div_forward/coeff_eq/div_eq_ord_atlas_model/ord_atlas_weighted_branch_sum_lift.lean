module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas
public import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlasRepresents
public import HodgeAtoms.Nodes.«def».chow.branch_order
import HodgeAtoms.Nodes.«def».chow.stack_ord_atlas_public.ordAtlas.api
import HodgeAtoms.Nodes.«def».chow.chart_refinement_fraction_exists

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- At a point of a chart, either there is no codimension-one lift to the reduced
support and the chart order vanishes, or there is such a lift with a representing
pair of nonzerodivisors and the chart order is the branch order at the lift. -/
@[blueprint "def.chow.stack_chow_scheme.div_forward.coeff_eq.div_eq_ord_atlas_model.weighted_branch_sum.ord_atlas_eq_branch_order_lift"]
theorem ordAtlas_eq_zero_or_branchOrder {X : StackInGroupoids.{u}} {ξ : StackPoints X}
    {U : Scheme.{u}} [IsLocallyNoetherian U]
    (p : StackInGroupoids.Hom (schemeStack U) X) (x : U)
    (f : (functionField X ξ)ˣ) :
    (ordAtlas p x (f : functionField X ξ) = 0 ∧
      ¬ ∃ z : reducedClosedSubscheme (ordAtlasSupport ξ p),
        reducedClosedSubschemeι (ordAtlasSupport ξ p) z = x ∧ Order.coheight z = 1) ∨
    ∃ (z : reducedClosedSubscheme (ordAtlasSupport ξ p))
      (c d : nonZeroDivisors
        ((reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk z)),
      reducedClosedSubschemeι (ordAtlasSupport ξ p) z = x ∧ Order.coheight z = 1 ∧
      ordAtlasRepresents p (f : functionField X ξ) z (c, d) ∧
      ordAtlas p x (f : functionField X ξ) =
        branchOrder ((reducedClosedSubscheme (ordAtlasSupport ξ p)).presheaf.stalk z) c d := by
  classical
  by_cases hx : ∃ z : reducedClosedSubscheme (ordAtlasSupport ξ p),
      reducedClosedSubschemeι (ordAtlasSupport ξ p) z = x ∧ Order.coheight z = 1
  · obtain ⟨z, hzx, hz⟩ := hx
    obtain ⟨c, d, hrep⟩ := ordAtlas_fraction_exists ξ f p z
    exact Or.inr ⟨z, c, d, hzx, hz, hrep,
      ordAtlas_eq_branchOrder p x _ z hzx hz (c, d) hrep⟩
  · exact Or.inl ⟨ordAtlas_eq_zero_of_not_exists_lift p x _ hx, hx⟩

end HodgeAtoms.Stack
