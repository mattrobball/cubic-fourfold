module

public import Mathlib.Topology.Connected.Basic

public section
namespace HodgeAtoms

/-- A connected branch touching the central curve in at most one point is
contained in any member of a second closed branch decomposition that it meets
at any point. -/
theorem bigJFixed_branch_ranges {X I : Type*} [TopologicalSpace X] [Finite I]
    (A Z : Set X) (B : I → Set X) (hA : IsClosed A) (hZ : IsPreconnected Z)
    (hat : (Z ∩ A).Subsingleton) (hb : ∀ i, IsClosed (B i))
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : A ∪ (⋃ i, B i) = Set.univ)
    (i : I) (x : X) (hx : x ∈ Z) (hi : x ∈ B i) :
    Z ⊆ B i := by
  classical
  let W := ⋃ j : {j // j ≠ i}, B j
  have hW : IsClosed W := isClosed_iUnion_of_finite fun j => hb j
  have dis : Disjoint (B i) W := by
    refine Set.disjoint_left.mpr fun y hy hy' => ?_
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy'
    exact Set.disjoint_left.mp (hd i j (Ne.symm j.property)) hy hj
  have cover (y : X) (hy : y ∉ A) : y ∈ B i ∪ W := by
    have h : y ∈ A ∪ (⋃ i, B i) := hc.symm ▸ Set.mem_univ y
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (h.resolve_left hy)
    by_cases e : j = i
    · exact Or.inl (e ▸ hj)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)
  intro y hy
  by_contra hn
  have hsub : Z ⊆ B i ∪ (A ∪ W) := by
    intro z _
    by_cases h : z ∈ A
    · exact Or.inr (Or.inl h)
    · exact (cover z h).imp_right Or.inr
  have conn := isPreconnected_closed_iff.mp hZ
  obtain ⟨z,hz,hzi,hzw⟩ := conn _ _ (hb i) (hA.union hW) hsub ⟨x,hx,hi⟩
    ⟨y,hy,(hsub hy).resolve_left hn⟩
  have hza := hzw.resolve_right (Set.disjoint_left.mp dis hzi)
  have hsub' : Z ⊆ B i ∪ W := by
    intro u hu
    by_cases h : u ∈ A
    · exact Or.inl ((hat ⟨hz,hza⟩ ⟨hu,h⟩) ▸ hzi)
    · exact cover u h
  obtain ⟨u,_,hui,huw⟩ := conn _ _ (hb i) hW hsub' ⟨x,hx,hi⟩
    ⟨y,hy,(hsub' hy).resolve_left hn⟩
  exact Set.disjoint_left.mp dis hui huw

end HodgeAtoms
