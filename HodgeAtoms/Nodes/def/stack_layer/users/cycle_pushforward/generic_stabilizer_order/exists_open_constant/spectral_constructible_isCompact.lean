module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Constructible

public section

open TopologicalSpace Topology

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- In a compact prespectral space with a quasi-separated open lattice (e.g. an affine scheme),
every constructible set is compact. -/
@[blueprint "spectral_constructible_isCompact"]
theorem spectral_constructible_isCompact {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [QuasiSeparatedSpace X] [PrespectralSpace X] {s : Set X}
    (hsc : IsConstructible s) : IsCompact s := by
  classical
  by_cases hX : Nonempty X
  · -- index the basis of compact open sets by themselves
    let b : {U : Set X // IsOpen U ∧ IsCompact U} → Set X := Subtype.val
    have hbasis : IsTopologicalBasis (Set.range b) := by
      convert PrespectralSpace.isTopologicalBasis (X := X) with U
      simp [b]
    have hnonempty : Nonempty {U : Set X // IsOpen U ∧ IsCompact U} := by
      obtain ⟨x⟩ := hX
      obtain ⟨v, ⟨i, rfl⟩, hxv, _⟩ :=
        hbasis.exists_subset_of_mem_open (u := Set.univ) (Set.mem_univ x) isOpen_univ
      exact ⟨⟨b i, i.2⟩⟩
    have hcompact : ∀ i, IsCompact (b i) := fun i ↦ i.2.2
    -- induction over the constructible Boolean subalgebra, with `P s _ = IsRetrocompact s`
    have hind : IsRetrocompact s := IsConstructible.induction_of_isTopologicalBasis (b := b) (P := fun t _ => IsRetrocompact t)
      hbasis hcompact
      (sdiff := fun i s _ => by
        refine fun {U} hUcomp hUopen => ?_
        -- `(b i \ ⋃ j ∈ s, b j) ∩ U` is a closed subset of the compact open `b i ∩ U`
        have hbV : IsCompact (b i ∩ U) := IsCompact.inter_of_isOpen (hcompact i) hUcomp i.2.1 hUopen
        have hF : IsClosed (⋃ j ∈ s, b j)ᶜ := (isOpen_biUnion fun j _ ↦ j.2.1).isClosed_compl
        have hEq : ((b i : Set X) \ ⋃ j ∈ s, b j) ∩ U = (b i ∩ U) ∩ (⋃ j ∈ s, b j)ᶜ := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_compl_iff]
          tauto
        rw [hEq]
        exact hbV.inter_right hF)
      (union := fun s _ t _ hs' ht' => by
        refine fun {U} hUcomp hUopen => ?_
        rw [Set.union_inter_distrib_right]
        exact (hs' hUcomp hUopen).union (ht' hUcomp hUopen))
      s hsc
    exact hind.isCompact
  · have : IsEmpty X := not_nonempty_iff.mp hX
    have hs_empty : s = ∅ := Set.eq_empty_of_forall_notMem fun x ↦ absurd ⟨x⟩ hX
    rw [hs_empty]
    exact isCompact_empty

end HodgeAtoms.Stack.IntegralSubstack
