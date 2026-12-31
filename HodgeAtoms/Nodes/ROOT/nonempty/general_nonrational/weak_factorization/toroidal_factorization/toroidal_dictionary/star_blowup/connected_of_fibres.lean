module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Connected.Basic

/-!
# A subset with connected fibres over a connected set is connected
-/

public section

namespace HodgeAtoms

/-- Let `f` map the subset `A` of `X` into the connected subset `c` of `Y`. If the fibres of `A`
over the points of `c` are connected and nonempty, and `A` is open over `c`, then `A` is
connected. -/
theorem isPreconnected_of_isConnected_fibres {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {A : Set X} {c : Set Y} (hc : IsPreconnected c) (hA : ∀ x ∈ A, f x ∈ c)
    (hfib : ∀ y ∈ c, IsConnected (A ∩ f ⁻¹' {y}))
    (hopen : ∀ O : Set X, IsOpen O → ∀ x ∈ A ∩ O, ∃ N : Set Y, IsOpen N ∧ f x ∈ N ∧
      c ∩ N ⊆ f '' (A ∩ O)) : IsPreconnected A := by
  intro u v hu hv huv hAu hAv
  let N (O : Set X) : Set Y := ⋃₀ {N | IsOpen N ∧ c ∩ N ⊆ f '' (A ∩ O)}
  have hN (O : Set X) : IsOpen (N O) := isOpen_sUnion fun M hM => hM.1
  have hNsub (O : Set X) {y : Y} (hy : y ∈ c) (hyN : y ∈ N O) : ∃ x ∈ A ∩ O, f x = y := by
    obtain ⟨M, hM, hyM⟩ := hyN
    exact hM.2 ⟨hy, hyM⟩
  have hmem {O : Set X} (hO : IsOpen O) {x : X} (hx : x ∈ A ∩ O) : f x ∈ N O := by
    obtain ⟨M, hM, hxM, hsub⟩ := hopen O hO x hx
    exact ⟨M, ⟨hM, hsub⟩, hxM⟩
  have hcov : c ⊆ N u ∪ N v := by
    intro y hy
    obtain ⟨x, hxA, rfl⟩ := (hfib y hy).nonempty
    exact (huv hxA).imp (fun h => hmem hu ⟨hxA, h⟩) (fun h => hmem hv ⟨hxA, h⟩)
  obtain ⟨x, hx⟩ := hAu
  obtain ⟨x', hx'⟩ := hAv
  obtain ⟨y, hy, hyu, hyv⟩ := hc (N u) (N v) (hN u) (hN v) hcov ⟨f x, hA x hx.1, hmem hu hx⟩
    ⟨f x', hA x' hx'.1, hmem hv hx'⟩
  obtain ⟨a, ha, hay⟩ := hNsub u hy hyu
  obtain ⟨a', ha', hay'⟩ := hNsub v hy hyv
  obtain ⟨z, hz, hzu⟩ := (hfib y hy).isPreconnected u v hu hv
    (Set.inter_subset_left.trans huv) ⟨a, ⟨ha.1, hay⟩, ha.2⟩ ⟨a', ⟨ha'.1, hay'⟩, ha'.2⟩
  exact ⟨z, hz.1, hzu⟩

end HodgeAtoms
