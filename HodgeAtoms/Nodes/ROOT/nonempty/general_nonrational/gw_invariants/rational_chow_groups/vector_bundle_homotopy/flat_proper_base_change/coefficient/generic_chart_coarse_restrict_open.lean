module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_coarse_restrict_map

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Minted sub-step of `genericChartIntegralNbhdRank_exists`: the coarse
factorisation modification of a chart whiskers along the scheme-stack map
of an open immersion. Given the modification for `a₁` and `s₁`, left
whisker by `schemeStackMap Ω.ι` (`StrongTrans.whiskerLeft`), reassociate
the vertical compositions, and rewrite
`yoneda.map (Ω.ι ≫ s₁) = yoneda.map Ω.ι ≫ yoneda.map s₁` under
`ofPresheafHom`. -/
@[blueprint "generic_chart_coarse_restrict_open"]
theorem genericChartCoarseRestrictOpen {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack X)
    (B : Scheme.{u})
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (U₁ : Scheme.{u})
    (a₁ : StackInGroupoids.Hom (schemeStack U₁) V.W.toStack)
    (s₁ : U₁ ⟶ B)
    (hcoarse₁ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a₁.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map s₁ ≫ jB))))
    (Ω : U₁.Opens) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap Ω.ι).vcomp a₁).vcomp
        (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Ω.ι ≫ s₁) ≫ jB))) := by
  exact genericChartCoarseRestrictMap V B jB U₁ a₁ s₁ hcoarse₁ Ω.toScheme Ω.ι

end HodgeAtoms.Stack
