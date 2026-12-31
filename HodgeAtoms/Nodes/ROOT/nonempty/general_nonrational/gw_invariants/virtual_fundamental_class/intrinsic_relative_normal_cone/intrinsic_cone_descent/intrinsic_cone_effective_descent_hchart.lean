module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.morphism_identifies
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hchart.pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hchart.pullback_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hchart.transport_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.intrinsic_cone_effective_descent_hchart.paste_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.equivariant_cone_chart_restriction_public.EquivariantConeChartRestriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.IntrinsicConeDescent

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- A global equivariant inclusion whose chart restriction is identified with the
local equivariant inclusion satisfies the equivariant cone chart restriction
condition on that chart: the pullback of the global inclusion is the chart
inclusion, transported along the equivalence from `morphismIdentifies`. -/
theorem intrinsicConeEffectiveDescentChartRestriction
    {X C₀ N : StackInGroupoids.{0}} {B U : Scheme.{0}}
    {πC₀ : C₀.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πN : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {baseMap : X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor}
    {actC₀ : HodgeAtoms.Cones.PointedContractingA1Action X C₀ πC₀ baseMap}
    {actN : HodgeAtoms.Cones.PointedContractingA1Action X N πN baseMap}
    (incl₀ : HodgeAtoms.Cones.EquivariantMorphism actC₀ actN)
    (t : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ground : U ⟶ B) (overGround : t ≫ baseMap ≅ HodgeAtoms.schemeStackMap ground)
    {Q : StackInGroupoids.{0}}
    {πQ : Q.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {actQ : HodgeAtoms.Cones.PointedContractingA1Action
      (schemeStack U) Q πQ (HodgeAtoms.schemeStackMap ground)}
    (eqQ : HodgeAtoms.Cones.EquivariantMorphism actQ
      (actN.pullback t (HodgeAtoms.schemeStackMap ground) overGround))
    (hqClosed : IsClosedImmersion eqQ.φ)
    (hident : morphismIdentifies eqQ.φ
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} incl₀.φ
        (TauCeti.Stack.twoFiberProduct.fst.{1, 0} πN t))) :
    EquivariantConeChartRestriction incl₀ t ground overGround eqQ := by
  obtain ⟨⟨e, ⟨θ⟩⟩, -⟩ := (morphismIdentifies_iff _ _).mp hident
  obtain ⟨eqC, left, hφ, h1, h2, h3⟩ := exists_pullbackEquivariantMorphism incl₀
    (fun T => (HodgeAtoms.Cones.EquivariantMorphism.zeroMod_actMod_over incl₀ T).1)
    (fun T => (HodgeAtoms.Cones.EquivariantMorphism.zeroMod_actMod_over incl₀ T).2)
    (pullback_baseChangeComparisonLaws actC₀ t (HodgeAtoms.schemeStackMap ground) overGround)
    (pullbackZeroProjection_over actC₀ t (HodgeAtoms.schemeStackMap ground) overGround)
    (pointedPullbackScalarProjection_over actC₀ t (HodgeAtoms.schemeStackMap ground) overGround)
    (pullback_baseChangeComparisonLaws actN t (HodgeAtoms.schemeStackMap ground) overGround)
    (pullbackZeroProjection_over actN t (HodgeAtoms.schemeStackMap ground) overGround)
    (pointedPullbackScalarProjection_over actN t (HodgeAtoms.schemeStackMap ground) overGround)
  have hE := isEquivalence_paste_app incl₀.φ πN πC₀ t incl₀.overX
  have hff : ∀ b : LocallyDiscrete Scheme.{0}ᵒᵖ,
      ((eqQ.φ.app b).toFunctor).Full ∧ ((eqQ.φ.app b).toFunctor).Faithful := fun b =>
    (isClosedImmersion_fibrewise_fullyFaithful _ hqClosed b.as.unop).symm
  obtain ⟨E, ⟨sq⟩⟩ := exists_equivalence_over_of_fibrewise _ hE e _ eqQ.φ θ eqC.φ
    (TauCeti.Stack.twoFiberProduct.liftCompSnd.{1, 0} incl₀.φ
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} πN t) _ _ _ ≪≫ eqToIso hφ.symm)
  obtain ⟨eqLocal, sq', hψ, k1, k2, k3⟩ :=
    exists_equivariantMorphism_of_square eqC eqQ hff E.hom sq
  exact (equivariantConeChartRestriction_iff incl₀ t ground overGround eqQ).mpr
    ⟨{ eqC := eqC, eqLocal := eqLocal, equivalence := E, left := left, square := sq' }, hψ.symm,
      (EquivariantConeChartRestrictionWitness.overSource_iff _ _ _ _ _ _).mpr h1,
      (EquivariantConeChartRestrictionWitness.squareOverSourceAndZero_iff _ _ _ _ _ _).mpr ⟨k1, k2⟩,
      (EquivariantConeChartRestrictionWitness.pullbackZero_iff _ _ _ _ _ _).mpr h2,
      (EquivariantConeChartRestrictionWitness.pullbackScalar_iff _ _ _ _ _ _).mpr h3,
      (EquivariantConeChartRestrictionWitness.squareScalar_iff _ _ _ _ _ _).mpr k3⟩

end HodgeAtoms.Stack
