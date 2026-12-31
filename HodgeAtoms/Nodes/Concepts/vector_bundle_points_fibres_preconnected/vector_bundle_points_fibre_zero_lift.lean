module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import Mathlib.Topology.Connected.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.points_map_continuous_exists_unique

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The zero section induces a point above each point of the base. -/
@[blueprint "vector_bundle_points_fibre_zero_lift"]
theorem vectorBundle_pointsMap_zero_section_lifts
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) {r : ℕ}
    (M : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r M)
    (x : dmFiniteTypeProperStacks.points X) :
    (Classical.choose (points_map_continuous V.proj))
      ((Classical.choose (points_map_continuous V.zero)) x) = x := by
  have spec_zero : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      (Classical.choose (points_map_continuous V.zero))
          (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme V.total T
          (Pseudofunctor.StrongTrans.vcomp t V.zero) s :=
    (Classical.choose_spec (points_map_continuous V.zero)).2
  have spec_proj : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.total)
      (s : T),
      (Classical.choose (points_map_continuous V.proj))
          (dmFiniteTypeProperStacks.pointOfScheme V.total T t s) =
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp t V.proj) s :=
    (Classical.choose_spec (points_map_continuous V.proj)).2
  have hspec : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      ((Classical.choose (points_map_continuous V.proj)) ∘
          (Classical.choose (points_map_continuous V.zero)))
        (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp t
            (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)) s := by
    intro T t s
    change (Classical.choose (points_map_continuous V.proj))
        ((Classical.choose (points_map_continuous V.zero))
          (dmFiniteTypeProperStacks.pointOfScheme X T t s)) =
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp t
          (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)) s
    rw [spec_zero T t s, spec_proj T (Pseudofunctor.StrongTrans.vcomp t V.zero) s]
    change dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp t
          (Pseudofunctor.StrongTrans.vcomp V.zero V.proj)) s =
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp t
          (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)) s
    rw [V.proj_zero]
  have hid : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      id (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme X T
          (Pseudofunctor.StrongTrans.vcomp t
            (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)) s := by
    intro T t s
    rfl
  obtain ⟨f, _hPf, huniq⟩ := points_map_continuous_existsUnique
    (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
  have hcont : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology X)
      ((Classical.choose (points_map_continuous V.proj)) ∘
        (Classical.choose (points_map_continuous V.zero))) := by
    apply continuous_def.mpr
    intro s hs
    exact @IsOpen.preimage (dmFiniteTypeProperStacks.points X)
      (dmFiniteTypeProperStacks.points V.total)
      (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology V.total)
      (Classical.choose (points_map_continuous V.zero))
      (Classical.choose_spec (points_map_continuous V.zero)).1 _
      (@IsOpen.preimage (dmFiniteTypeProperStacks.points V.total)
        (dmFiniteTypeProperStacks.points X)
        (dmFiniteTypeProperStacks.pointsTopology V.total)
        (dmFiniteTypeProperStacks.pointsTopology X)
        (Classical.choose (points_map_continuous V.proj))
        (Classical.choose_spec (points_map_continuous V.proj)).1 _ hs)
  have hcomp : ((Classical.choose (points_map_continuous V.proj)) ∘
      (Classical.choose (points_map_continuous V.zero))) = id :=
    (huniq _ ⟨hcont, hspec⟩).trans
      (huniq _ ⟨@continuous_id _ (dmFiniteTypeProperStacks.pointsTopology X), hid⟩).symm
  have hx := congrFun hcomp x
  simpa using hx

end HodgeAtoms.Stack
