module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Combinatorics.Quiver.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Pairwise
public import Mathlib.Order.SetNotation
public import Mathlib.Topology.Defs.Basic
public section

open AlgebraicGeometry TopologicalSpace

/-- Pulling back a finite disjoint clopen cover along a scheme morphism gives a finite
disjoint clopen cover of the source. -/
@[blueprint "analytic_chern_flat_restriction_y_preimage_partition"]
theorem analyticChernFlatRestrictionYPreimagePartition
    {X Y : Scheme} (f : X ⟶ Y) (m : ℕ) (V : Fin m → Y.Opens)
    (hVcl : ∀ i, IsClopen (V i).carrier)
    (hVpair : Pairwise fun i j => Disjoint (V i).carrier (V j).carrier)
    (hVcover : (⋃ i, (V i).carrier) = Set.univ) :
    (∀ i, IsClopen ((f ⁻¹ᵁ V i).carrier)) ∧
      (Pairwise fun i j => Disjoint ((f ⁻¹ᵁ V i).carrier) ((f ⁻¹ᵁ V j).carrier)) ∧
      (⋃ i, (f ⁻¹ᵁ V i).carrier) = Set.univ := by
  constructor
  · intro i
    exact (hVcl i).preimage f.continuous
  constructor
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro x hxi hxj
    exact (Set.disjoint_left.mp (hVpair hij)) (by simpa using hxi) (by simpa using hxj)
  · ext x
    constructor
    · intro _
      exact Set.mem_univ _
    · intro _
      have hx : f x ∈ ⋃ i, (V i).carrier := by
        rw [hVcover]
        exact Set.mem_univ _
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨i, by simpa using hi⟩

end
