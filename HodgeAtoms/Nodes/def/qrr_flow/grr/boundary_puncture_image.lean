module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Maps.Basic
public section
namespace HodgeAtoms

/-- If `i` is a closed embedding, the preimage of `R` is `p`, the complement of `p`
is preconnected, and the complement of `p` is dense, then the range of `i` minus
`R` is preconnected and its closure is the range of `i`. -/
theorem qrrPunctureImage {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (i : X → Y) (hi : Topology.IsClosedEmbedding i) (R : Set Y) (p : Set X)
    (hp : i ⁻¹' R = p) (hc : IsPreconnected pᶜ) (hd : closure pᶜ = Set.univ) :
    IsPreconnected (Set.range i \ R) ∧ closure (Set.range i \ R) = Set.range i := by
  have hrange : Set.range i \ R = i '' pᶜ := by
    ext y
    constructor
    · intro hy
      obtain ⟨⟨x, rfl⟩, hxR⟩ := hy
      refine ⟨x, ?_, rfl⟩
      intro hxp
      apply hxR
      have hx : x ∈ i ⁻¹' R := by
        rw [hp]
        exact hxp
      exact hx
    · intro hy
      obtain ⟨x, hx, rfl⟩ := hy
      refine ⟨⟨x, rfl⟩, ?_⟩
      intro hiR
      apply hx
      have hx' : x ∈ i ⁻¹' R := hiR
      rw [hp] at hx'
      exact hx'
  refine ⟨?_, ?_⟩
  · rw [hrange]
    exact hc.image i hi.continuous.continuousOn
  · rw [hrange, hi.isClosedMap.closure_image_eq_of_continuous hi.continuous, hd,
      Set.image_univ]

end HodgeAtoms
