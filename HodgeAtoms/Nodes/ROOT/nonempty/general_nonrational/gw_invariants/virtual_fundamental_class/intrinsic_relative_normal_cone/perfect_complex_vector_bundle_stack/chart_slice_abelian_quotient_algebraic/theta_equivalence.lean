module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.site_p

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe v u w

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)] (U : AsSmall.{1} F.CoGrothendieck)

/-- If the composite of the chart functor `θ : Over W ⥤ Over U` with the chart equivalence
`skelP` is naturally isomorphic to the identity, then `θ` itself is an equivalence. -/
@[blueprint "csa_theta_equivalence"]
theorem skel_theta
    (θ : Over ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).obj U).base.left ⥤ Over U)
    (hp : (skelP F U).IsEquivalence) (ν : θ ⋙ skelP F U ≅ 𝟭 _) : θ.IsEquivalence := by
  haveI := hp
  have : (θ ⋙ skelP F U).IsEquivalence := Functor.isEquivalence_of_iso ν.symm
  exact Functor.isEquivalence_of_comp_right θ (skelP F U)

end HodgeAtoms.Stack
