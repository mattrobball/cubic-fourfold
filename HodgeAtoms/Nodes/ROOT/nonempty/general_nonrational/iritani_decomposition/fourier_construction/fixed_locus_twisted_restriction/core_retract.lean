module
public import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.ContinuousOn

public section
namespace HodgeAtoms

/-- If closed disjoint arms meet a preconnected centre once each,
and none extends its attachment component inside a given set, the
component through any point of the centre is the centre itself. -/
theorem bigJFixed_core_retract {X I : Type*} [TopologicalSpace X] [Finite I]
    (A Z : Set X) (B : I → Set X) (p : I → X) (x : X)
    (ca : IsClosed A) (cb : ∀ i, IsClosed (B i)) (pc : IsPreconnected A)
    (hx : x ∈ A) (az : A ⊆ Z) (cover : ∀ y, y ∈ A ∨ ∃ i, y ∈ B i)
    (dis : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (meet : ∀ i, B i ∩ A = {p i})
    (arm : ∀ i, connectedComponentIn (Z ∩ B i) (p i) ⊆ A) :
    connectedComponentIn Z x = A := by
  classical
  refine Set.Subset.antisymm ?_ (pc.subset_connectedComponentIn hx az)
  intro y hy
  rcases cover y with ha|⟨i,hi⟩
  · exact ha
  let C := A ∪ ⋃ j : {j // i ≠ j}, B j.val
  have cc : IsClosed C := ca.union (isClosed_iUnion_of_finite fun j => cb j.val)
  have pi : p i ∈ B i ∩ A := by rw [meet]; exact Set.mem_singleton _
  let r := fun z => if z ∈ B i then z else p i
  have ri (z) (hz : z ∈ B i) : r z = z := by simp [r,hz]
  have rc (z) (hz : z ∈ C) : r z = p i := by
    by_cases h : z ∈ B i
    · rw [ri z h]
      rcases hz with a|u
      · exact Set.mem_singleton_iff.mp (meet i ▸ (show z ∈ B i ∩ A from ⟨h,a⟩))
      · obtain ⟨j,hj⟩ := Set.mem_iUnion.mp u
        exact (Set.disjoint_left.mp (dis _ _ j.property) h hj).elim
    simp [r,h]
  have cont : Continuous r := by
    have eq : B i ∪ C = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      rcases cover z with h|⟨j,h⟩
      · exact .inr (.inl h)
      by_cases hj : i = j
      · exact .inl (hj.symm ▸ h)
      exact .inr (.inr (Set.mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩))
    rw [← continuousOn_univ,← eq,continuousOn_union_iff_of_isClosed (cb i) cc]
    exact ⟨continuousOn_id.congr (fun z hz => ri z hz),
      continuousOn_const.congr (fun z hz => rc z hz)⟩
  apply arm i
  have sub : r '' Z ⊆ Z ∩ B i := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases h : z ∈ B i
    · rw [ri z h]
      exact ⟨hz,h⟩
    rw [show r z = p i by simp [r,h]]
    exact ⟨az pi.2,pi.1⟩
  apply connectedComponentIn_mono _ sub
  rw [← rc x (.inl hx)]
  exact cont.continuousOn.image_connectedComponentIn_subset (az hx) ⟨y,hy,ri y hi⟩
end HodgeAtoms
