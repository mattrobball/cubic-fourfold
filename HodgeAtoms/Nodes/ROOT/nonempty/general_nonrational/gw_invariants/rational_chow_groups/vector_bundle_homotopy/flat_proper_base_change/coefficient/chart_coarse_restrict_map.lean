module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The coarse factorisation modification of a chart whiskers along the
scheme-stack map of any scheme morphism: given the modification for `a₁`
and `s₁`, left whisker by `schemeStackMap i`
(`StrongTrans.whiskerLeft`), reassociate the vertical compositions, and
rewrite `yoneda.map (i ≫ s₁) = yoneda.map i ≫ yoneda.map s₁` under
`ofPresheafHom` (via `Pseudofunctor.ofPresheafMapComp`). The case of an
`Opens` inclusion is `genericChartCoarseRestrictOpen`; this form takes an
arbitrary morphism `i`, as supplied by `genericChartPullbackScheme`.
Step of `genericFiberPullbackFiniteChart_exists`. -/
@[blueprint "chart_coarse_restrict_map"]
theorem genericChartCoarseRestrictMap {K : Type u} [Field K]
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
    (U₂ : Scheme.{u}) (i : U₂ ⟶ U₁) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap i).vcomp a₁).vcomp
        (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (i ≫ s₁) ≫ jB))) := by
  obtain ⟨Γ⟩ := hcoarse₁
  have e : yoneda.map i ≫ (yoneda.map s₁ ≫ jB)
      = yoneda.map (i ≫ s₁) ≫ jB := by
    rw [Functor.map_comp, CategoryTheory.Category.assoc]
  have hw := Pseudofunctor.StrongTrans.whiskerLeft (schemeStackMap i) ⟨Γ⟩
  have ha := (Pseudofunctor.StrongTrans.associator (schemeStackMap i) a₁
    (selectedCoarseDenseAffineOpen X V).2.1.left).hom
  have hstep := ha.as.vcomp hw.as
  have hlast := ((Pseudofunctor.ofPresheafMapComp (yoneda.map i)
      (yoneda.map s₁ ≫ jB)).symm ≪≫
      eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom e)).hom
  exact ⟨hstep.vcomp hlast.as⟩

end HodgeAtoms.Stack
