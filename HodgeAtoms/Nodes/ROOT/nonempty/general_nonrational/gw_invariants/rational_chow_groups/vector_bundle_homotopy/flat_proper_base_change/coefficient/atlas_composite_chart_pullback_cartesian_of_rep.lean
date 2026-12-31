module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A scheme representation of a 2-fibre product gives a 2-Cartesian
square: given an algebraic-space representation `R` of the 2-fibre
product of the composite `aH ≫ q` with a chart `aV1 : U1 ⟶ V`, a scheme
`P` with an isomorphism `e : yoneda.obj P ≅ R.space`, and scheme morphisms
`h0 : P ⟶ U1`, `ρ0 : P ⟶ H` compatible with `R.toBase` and `R.toSource`
along `e`, the square formed by `ρ0`, `h0`, the composite and the chart
is 2-Cartesian. Route: the first projection built from `e` and `R` is
equal to the stack map of `ρ0` (components agree by `hρ0`, naturality
cells are forced since the fibres over `H` are discrete), and the
second projection is the one of `spaceRep_isTwoCartesian`; that lemma
then gives the square. Step 3 of
`atlas_composite_chart_pullback_spread_scheme_rep`. -/
@[blueprint "atlas_composite_chart_pullback_cartesian_of_rep"]
theorem atlasCompositeChartPullbackCartesianOfRep {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (H : Scheme.{u})
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (U1 : Scheme.{u})
    (aV1 : StackInGroupoids.Hom (schemeStack U1) V.W.toStack)
    (R : SpaceRep (aH.vcomp q.left) aV1)
    (P : Scheme.{u}) (h0 : P ⟶ U1) (ρ0 : P ⟶ H)
    (e : yoneda.obj P ≅ R.space)
    (hh0 : yoneda.map h0 = e.hom ≫ R.toBase)
    (hρ0 : yoneda.map ρ0 = e.hom ≫ R.toSource) :
    IsTwoCartesian (HodgeAtoms.schemeStackMap ρ0)
      (HodgeAtoms.schemeStackMap h0) (aH.vcomp q.left) aV1 := by
  classical
  have thinH : ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (schemeStack H).toSchPseudofunctor.obj b) (k l : x ⟶ y), k = l := by
    intro b x y k l
    let x' : ULift.{u + 1} (Discrete ((yoneda.obj H).obj b.as)) := x
    let y' : ULift.{u + 1} (Discrete ((yoneda.obj H).obj b.as)) := y
    exact Subsingleton.elim (α := x'.down ⟶ y'.down) k l
  have happ : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      ((HodgeAtoms.Stack.ofPresheafHom e.hom ≫ R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (aH.vcomp q.left) aV1).app b) =
      ((HodgeAtoms.schemeStackMap ρ0).app b) := by
    intro b
    have hobj : ∀ x : (schemeStack P).toSchPseudofunctor.obj b,
        ((HodgeAtoms.Stack.ofPresheafHom e.hom ≫ R.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (aH.vcomp q.left) aV1).app b).toFunctor.obj x =
        ((HodgeAtoms.schemeStackMap ρ0).app b).toFunctor.obj x := by
      intro x
      have hsrc : R.toSource.app b.as (e.hom.app b.as x.down.as) = x.down.as ≫ ρ0 := by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app hρ0 b.as) x.down.as
        simpa [NatTrans.comp_app] using h.symm
      show ((R.equiv b.as).obj ⟨⟨e.hom.app b.as x.down.as⟩⟩).fst =
        ((HodgeAtoms.schemeStackMap ρ0).app b).toFunctor.obj x
      rw [HodgeAtoms.schemeStackMap_def]
      apply pt_injective
      exact hsrc
    apply Cat.Hom.ext
    apply CategoryTheory.Functor.ext hobj
  have aux : ∀ η θ : (schemeStack P).toSchPseudofunctor ⟶
        (schemeStack H).toSchPseudofunctor,
      (∀ b, η.app b = θ.app b) → η = θ := by
    intro η θ happ'
    have happf : η.app = θ.app := funext happ'
    cases η
    cases θ
    dsimp only at happf
    subst happf
    congr 1
    funext a b f
    apply Iso.ext <;> ext x <;> exact thinH _ _ _ _ _
  have hqeq : (HodgeAtoms.Stack.ofPresheafHom e.hom ≫ R.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (aH.vcomp q.left) aV1) =
      HodgeAtoms.schemeStackMap ρ0 :=
    aux _ _ happ
  have hh0pre : h0 = yoneda.preimage (e.hom ≫ R.toBase) := by
    rw [← hh0, yoneda.preimage_map]
  subst hh0pre
  rw [← hqeq]
  exact HodgeAtoms.Stack.spaceRep_isTwoCartesian (aH.vcomp q.left) aV1 R e

end HodgeAtoms.Stack
