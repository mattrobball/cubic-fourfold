module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Maps.Basic
import TauCeti.Topology.Frontier

/-!
# The frontier of an image under a map with preconnected fibres

For a map `q` whose fibres are preconnected and a subset `F` of the source,
every point of `q '' F` that also lies in `q '' closure Fᶜ` lies in
`q '' frontier F`. Hence, when `q` is also a closed surjection and `F` is
closed, the frontier of `q '' F` is contained in `q '' frontier F`.
-/

public section

open Set

universe u v

namespace HodgeAtoms.Stack

/-- If every fibre of `q` is preconnected, then `q '' F ∩ q '' closure Fᶜ` is
contained in `q '' frontier F`. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.image_frontier_of_preconnected_fibres"]
theorem image_inter_image_closure_compl_subset_image_frontier
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hfib : ∀ y : Y, IsPreconnected (q ⁻¹' {y}))
    {F : Set X} :
    q '' F ∩ q '' closure Fᶜ ⊆ q '' frontier F := by
  intro y hy
  obtain ⟨a, haF, hay⟩ := hy.1
  obtain ⟨b, hbcl, hby⟩ := hy.2
  by_cases hbF : b ∈ F
  · have hbfront : b ∈ frontier F := by
      rw [frontier_eq_closure_inter_closure]
      exact ⟨subset_closure hbF, hbcl⟩
    exact ⟨b, hbfront, hby⟩
  · have h1 : ((q ⁻¹' {y}) ∩ F).Nonempty :=
      ⟨a, by rw [mem_preimage, mem_singleton_iff]; exact hay, haF⟩
    have h2 : ((q ⁻¹' {y}) \ F).Nonempty :=
      ⟨b, by rw [mem_preimage, mem_singleton_iff]; exact hby, hbF⟩
    obtain ⟨z, hzS, hzfront⟩ := (hfib y).inter_frontier_nonempty h1 h2
    exact ⟨z, hzfront, by rw [mem_preimage, mem_singleton_iff] at hzS; exact hzS⟩

/-- If `q` is a closed surjection with preconnected fibres and `F` is closed,
then `frontier (q '' F)` is contained in `q '' frontier F`. -/
theorem frontier_image_subset_image_frontier
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hqclosed : IsClosedMap q) (hqsurj : Function.Surjective q)
    (hfib : ∀ y : Y, IsPreconnected (q ⁻¹' {y}))
    {F : Set X} (hF : IsClosed F) :
    frontier (q '' F) ⊆ q '' frontier F := by
  have hDclosed : IsClosed (q '' F) := hqclosed F hF
  have hcompl : (q '' F)ᶜ ⊆ q '' closure Fᶜ := by
    intro y hy
    obtain ⟨b, hb⟩ := hqsurj y
    have hbF : b ∉ F := by
      intro hbF
      exact hy ⟨b, hbF, hb⟩
    exact ⟨b, subset_closure hbF, hb⟩
  have hclosure_compl : closure (q '' F)ᶜ ⊆ q '' closure Fᶜ :=
    closure_minimal hcompl (hqclosed _ isClosed_closure)
  intro y hy
  rw [frontier_eq_closure_inter_closure] at hy
  have hyD : y ∈ q '' F := by
    rw [hDclosed.closure_eq] at hy
    exact hy.1
  exact image_inter_image_closure_compl_subset_image_frontier hfib ⟨hyD, hclosure_compl hy.2⟩

end HodgeAtoms.Stack
