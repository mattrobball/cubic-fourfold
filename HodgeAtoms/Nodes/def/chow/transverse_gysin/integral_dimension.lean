module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.chowDimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.atlas_dim_le
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition.dimension_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.dimension_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.representable_open_immersion_flat_pure_zero
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.fibre_rank
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.closed_substack_finite

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- An integral closed substack of dimension `n` of a separated Deligne–Mumford stack of finite type over a
field has dimension `n` at every geometric point. -/
theorem hasDimensionAt_integralClosedSubstack {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (hX : IsSeparatedDMFiniteType X)
    (I : IntegralSubstack.IntegralClosedSubstack X) (n : ℕ) (hn : I.dimension = (n : WithBot ℕ∞))
    (x : GeometricPoint (I.W.toStackOver X).X) : HasDimensionAt (I.W.toStackOver X) x (n : ℤ) := by
  obtain ⟨U, p, -, hlft, het, hsurj, -, -⟩ := exists_affine_etale_atlas_krullDim_le (I.W.toStackOver X)
    (isSeparatedDMFiniteType_closedSubstack X hX I.W) ⟨x⟩
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) p.left := by
    refine ⟨het.1, het.2.1, fun S s => ?_⟩
    obtain ⟨R, π, hπ⟩ := het.2.2 S s
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let A : SmoothAtlas (I.W.toStackOver X).X.toSchPseudofunctor := ⟨U.left, p.left, hsm, hsurj⟩
  let _ := x.instField
  let _ := x.instIsAlgClosed
  obtain ⟨ι, ⟨φ⟩⟩ := A.lift_geometricPoint x.K
    ((x.point.app (.mk (op (Spec (CommRingCat.of x.K))))).toFunctor.obj
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of x.K)))
        (op (Spec (CommRingCat.of x.K)))).symm (𝟙 _)))
  have hpure := IntegralSubstack.atlas_isPureDimensional K X I n hn U.left p.left het hsurj
  have : LocallyOfFiniteType U.hom := hlft
  let _ : U.left.Over (Spec (CommRingCat.of K)) := ⟨U.hom⟩
  have : LocallyOfFiniteType (U.left ↘ Spec (CommRingCat.of K)) := hlft
  refine hasDimensionAt_of_etale_atlas_lift _ U p hlft het hsurj x ι φ n ?_
  rw [← tauCeti_topologicalKrullDimAt_eq_stacks]
  exact topologicalKrullDimAt_eq_of_isPureDimensional K hpure _

end HodgeAtoms.Stack
