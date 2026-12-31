module

public import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.IdentitySubgroup
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.QuasiProjectiveIdentityComponent

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

universe u

open Stacks.AlgebraicGeometry in
/-- An infinite quasi-compact group scheme locally of finite type over an algebraically
closed field has infinitely many points in its identity component. -/
theorem infinite_identityComponent_of_infinite {k : Type u} [Field k] [IsAlgClosed k]
    (G : Grp (Over (Spec (.of k)))) [LocallyOfFiniteType G.X.hom] [CompactSpace G.X.left]
    [Infinite G.X.left] : Infinite (identityComponent k G).carrier.X.left := by
  classical
  constructor
  intro hfin
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : LocallyConnectedSpace G.X.left :=
    Stacks.TopologicalSpace.IsLocallyNoetherianSpace.locallyConnectedSpace G.X.left
      (isLocallyNoetherianSpace_of_isLocallyNoetherian G.X.left)
  let C := _root_.ConnectedComponents G.X.left
  choose p hp using exists_rationalPoint_connectedComponents_mk G
  let f (c : C) : (identityComponent k G).carrier.X.left ⟶ G.X.left :=
    (identityComponent k G).ι.hom.hom.left ≫ (GrpObj.mulRight (p c ≫ GrpObj.inv)).inv.left
  -- The compact, locally connected space has finitely many components.
  -- Translating the identity component onto each of them covers the group.
  refine Infinite.not_finite (α := ↥G.X.left) (Finite.of_surjective
    (fun q : C × (identityComponent k G).carrier.X.left => f q.1 q.2) ?_)
  intro x
  let c : C := _root_.ConnectedComponents.mk x
  have hx : x ∈ Set.range (f c) := by
    rw [show Set.range (f c) = _ from range_identityComponent_ι_comp_mulRight_inv G (p c)]
    exact _root_.ConnectedComponents.coe_eq_coe'.mp (hp c).symm
  obtain ⟨z, hz⟩ := hx
  exact ⟨(c, z), hz⟩

end HodgeAtoms.Stack
