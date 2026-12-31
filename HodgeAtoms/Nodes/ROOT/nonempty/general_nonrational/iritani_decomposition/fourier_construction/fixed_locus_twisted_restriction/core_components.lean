module
public import StacksFrontier.Topology.Dimension.DimensionLEOne
public section
namespace HodgeAtoms

/-- On a Noetherian curve a closed connected locus containing a whole
component is a union of whole components. -/
theorem bigJFixed_core_components {X : Type*} [TopologicalSpace X] [T0Space X]
    [TopologicalSpace.NoetherianSpace X] [QuasiSober X] (dim : topologicalKrullDim X ≤ 1)
    {C : Set X} (hc : IsClosed C) (pc : IsPreconnected C)
    {D : Set X} (hd : D ∈ irreducibleComponents X) (sub : D ⊆ C)
    (z : X) (hz : z ∈ C) :
    ∃ E ∈ irreducibleComponents X, z ∈ E ∧ E ⊆ C := by
  let I := {E ∈ irreducibleComponents X | E ⊆ C}
  let J := {E ∈ irreducibleComponents X | ¬ E ⊆ C}
  let A := ⋃₀ I
  let B := ⋃ E ∈ J, (E ∩ C) \ A
  have fin := TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := X)
  have ca : IsClosed A := (fin.subset (show I ⊆ _ from fun _ h => h.1)).isClosed_sUnion
    fun E h => isClosed_of_mem_irreducibleComponents _ h.1
  have cb : IsClosed B := by
    apply (fin.subset (show J ⊆ _ from fun _ h => h.1)).isClosed_biUnion
    intro E h
    have ce := (isClosed_of_mem_irreducibleComponents _ h.1).inter hc
    have no : ∀ F ∈ irreducibleComponents X, ¬ F ⊆ E ∩ C := by
      intro F hF hsub
      have e := hF.eq_of_subset h.1.1 (hsub.trans Set.inter_subset_left)
      subst F
      exact h.2 (hsub.trans Set.inter_subset_right)
    have fe := Stacks.Topology.Dimension.finite_of_not_irreducibleComponent_subset dim ce no
    rw [← Set.biUnion_of_singleton ((E ∩ C) \ A)]
    exact (fe.subset Set.sdiff_subset).isClosed_biUnion fun x hx =>
      Stacks.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset dim ce no hx.1
  have cov : C ⊆ A ∪ B := by
    intro x hx
    by_cases ha : x ∈ A
    · exact .inl ha
    have ix := irreducibleComponent_mem_irreducibleComponents x
    have jx : irreducibleComponent x ∈ J :=
      ⟨ix,fun h => ha (Set.mem_sUnion.mpr ⟨_,⟨ix,h⟩,mem_irreducibleComponent⟩)⟩
    exact .inr (Set.mem_biUnion jx ⟨⟨mem_irreducibleComponent,hx⟩,ha⟩)
  have az : z ∈ A := by
    by_contra hn
    obtain ⟨x,hx⟩ := hd.1.1
    obtain ⟨y,_,hy,hb⟩ := isPreconnected_closed_iff.mp pc _ _ ca cb cov
      ⟨x,sub hx,Set.mem_sUnion.mpr ⟨D,⟨hd,sub⟩,hx⟩⟩ ⟨z,hz,(cov hz).resolve_left hn⟩
    obtain ⟨E,_,he⟩ := Set.mem_iUnion₂.mp hb
    exact he.2 hy
  obtain ⟨E,⟨hE,e⟩,he⟩ := Set.mem_sUnion.mp az
  exact ⟨E,hE,he,e⟩
end HodgeAtoms
