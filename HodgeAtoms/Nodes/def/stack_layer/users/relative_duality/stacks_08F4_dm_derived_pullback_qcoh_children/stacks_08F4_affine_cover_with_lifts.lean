module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_presheaf_restriction
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_affine_cover

public section
namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

universe u

/-- For a morphism `g : Y ⟶ X` of Deligne–Mumford stacks there are affine étale covers
`U` of `X` and `V` of `Y` such that every member of `V` admits a lift to some member of `U`. -/
@[blueprint "stacks_08F4_affine_cover_with_lifts"]
theorem stacks08F4AffineCoverWithLifts
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) :
    ∃ (I : Type (u + 2)) (U : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (J : Type (u + 2)) (V : J → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor),
      (etaleTopology X.toSchPseudofunctor).CoversTop U ∧
      (etaleTopology Y.toSchPseudofunctor).CoversTop V ∧
      (∀ i, IsAffineEtaleObject (U i)) ∧
      ∀ j, IsAffineEtaleObject (V j) ∧
        ∃ i, Nonempty ((sectionPairPresheaf g (U i) hX hY).obj (op (V j))) := by
  let I₀ := {U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor // IsAffineEtaleObject U}
  let I := ULift.{u + 2, u + 1} I₀
  let U : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor := fun i => (ULift.down i).val
  have hUcov : (etaleTopology X.toSchPseudofunctor).CoversTop U := by
    intro W
    refine (etaleTopology X.toSchPseudofunctor).superset_covering ?_
      (affineEtale_coversByProperty X.toSchPseudofunctor W)
    rintro Z f ⟨Y₀, h, k, hY₀, rfl⟩
    exact ⟨ULift.up ⟨Y₀, hY₀⟩, ⟨h⟩⟩
  obtain ⟨J, V, hVcov, hVaff⟩ :=
    etalePerfectPullbackAffineCover g hX hY I U hUcov
  exact ⟨I, U, J, V, hUcov, hVcov, fun i => (ULift.down i).2, hVaff⟩

end HodgeAtoms.Stack
