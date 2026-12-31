module

import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.detection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.integral_lift
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.to_point

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.torsor_atlas
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_pure_dim
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_surjective_geom_point_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.disjoint_specialization
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.is_representable_with_postcomp_of_equivalence_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_comp_of_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- If a split rank-r torus quotient is equivalent to an integral closed substack of dimension d in a separated finite type DM stack, its source is nonempty of pure dimension d+r. -/
theorem equivariantIntegralSubstackDimension
    {M : StackOver (Spec (CommRingCat.of k))} (hM : IsSeparatedDMFiniteType M)
    (I : IntegralSubstack.IntegralClosedSubstack M) (d : ℕ)
    (hd : I.dimension = WithBot.some (d : ℕ∞))
    (V : AffineEquivariantDMStack k r)
    (l : StackOver.Hom (stackActionQuotient Tgrp V.stack V.action) (I.W.toStackOver M))
    (hl : l.left.IsFiberwiseEquiv) :
    Nonempty (GeometricPoint V.toStackOver.X) ∧
    IsPureRelativeDimensionDMStacks V.toStackOver.toBase (d + r) := by
  classical
  obtain ⟨A, p, he, hs⟩ := I.etaleAtlas_exists
  let Q := stackActionQuotient Tgrp V.stack V.action
  obtain ⟨j, _, ⟨hj⟩, ⟨hlj⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv l hl
  let a : StackInGroupoids.Hom (schemeStack A) Q.X := p.vcomp j.left
  have hae : IsRepresentableWith (HoldsViaSome @Etale) a :=
    isRepresentableWith_postcomp_of_equivalenceData he j.left l.left hj hlj
  have has : IsRepresentableWith (HoldsViaSome @Surjective) a :=
    isRepresentableWith_postcomp_of_equivalenceData hs j.left l.left hj hlj
  obtain ⟨E, f, b, hsurj, hsm, hbe, hbs, hb⟩ := exists_torusQuotient_atlas_pullback V a hae has
  constructor
  · obtain ⟨z⟩ := integralClosedSubstack_nonempty_geometricPoint_self I
    obtain ⟨y, _⟩ := etaleSurjective_geomPointLift p he hs z.K z.point
    obtain ⟨g, _⟩ := schemeStackHom_representation y
    obtain ⟨w, _⟩ := hsurj.1 (g (Classical.arbitrary _))
    by_contra hn
    exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint V.toStackOver.X hn).false
      (StackPoints.ofScheme b w)
  · let z := (p.app ⟨op A⟩).toFunctor.obj
      (show ULift.{u+1} (Discrete (A ⟶ A)) from ⟨⟨𝟙 A⟩⟩)
    let σ := (I.W.toStackOver M).str z
    have hσ : LocallyOfFiniteType σ :=
      IntegralSubstack.chart_locallyOfFiniteType _ (closedSubstack_inherits_stack_properties M I).2.2 A p he
    have hpure := IntegralSubstack.atlas_isPureDimensional k M I d hd A p he hs
    have hdim : PureRelativeDimension d σ := by
      rw [pureRelativeDimension_iff_of_field σ]
      refine ⟨?_, hpure⟩
      rw [relativeDimensionLE_iff_of_field σ,
        TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents A]
      refine iSup_le fun C => ?_
      rw [TauCeti.isPureDimensional_iff.mp hpure C.val C.property]
    have hbase : yoneda.preimage (homOfStrongTrans (b.vcomp V.toStackOver.toBase)) = f ≫ σ :=
      hb.trans (congrArg (f ≫ ·) (j.str_app A z))
    obtain ⟨hsf, hfp⟩ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension f).mp hsm
    refine isPureRelativeDimensionDMStacks_of_atlas _ b hbe hbs _ ?_ ?_
    · rw [hbase]
      exact pureRelativeDimension_comp_of_flat f σ r d inferInstance inferInstance hσ hfp hdim
    · rw [hbase]
      infer_instance

end HodgeAtoms.Stack
