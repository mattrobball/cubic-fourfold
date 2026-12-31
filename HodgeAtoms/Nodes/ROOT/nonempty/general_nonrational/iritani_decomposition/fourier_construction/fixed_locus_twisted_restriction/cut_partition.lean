module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_piece
import Mathlib.Data.Finset.Sort

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- On a connected base each original marking of the cut family lies
on a unique side. Enumerate the retained indices in increasing order. -/
theorem bigJFixed_cut_partition {S : Scheme.{0}} [ConnectedSpace S] {n : ℕ}
    (C : PointedPrestableFamily S n) (σ : S ⟶ C.total)
    (sing : ∀ y, σ y ∉ C.toBase.smoothLocus)
    (U : Fin 2 → C.total.Opens) (hd : Disjoint (U 0 : Set C.total) (U 1))
    (hc : (U 0 : Set C.total) ∪ U 1 = (Set.range σ)ᶜ) :
    ∃ (m : Fin 2 → ℕ) (u : ∀ w, Fin (m w) ↪ Fin n),
      (∀ w, StrictMono (u w)) ∧ (∀ a, ∃ w b, u w b = a) ∧
      (∀ w b, Set.range (C.marking (u w b)) ⊆ U w) := by
  classical
  have hmark : ∀ a : Fin n, Set.range (C.marking a) ⊆
      (U 0 : Set C.total) ∪ (U 1 : Set C.total) := by
    intro a x hx
    have hxsm : x ∈ C.toBase.smoothLocus := C.range_marking_subset_smoothLocus a hx
    have hxnot : x ∉ Set.range σ := by
      rintro ⟨y, rfl⟩
      exact sing y hxsm
    have hxU : x ∈ (Set.range σ)ᶜ := hxnot
    rw [← hc] at hxU
    exact hxU
  have hside : ∀ a : Fin n, ∃ w : Fin 2,
      Set.range (C.marking a) ⊆ (U w : Set C.total) := by
    intro a
    by_cases hne : (Set.range (C.marking a) ∩ (U 0 : Set C.total)).Nonempty
    · exact ⟨0, IsPreconnected.subset_left_of_subset_union
        (TopologicalSpace.Opens.isOpen (U 0)) (TopologicalSpace.Opens.isOpen (U 1))
        hd (hmark a) hne (isPreconnected_range (Scheme.Hom.continuous (C.marking a)))⟩
    · refine ⟨1, fun x hx => ?_⟩
      rcases hmark a hx with hx0 | hx1
      · exact absurd ⟨x, hx, hx0⟩ hne
      · exact hx1
  refine ⟨fun w => (Finset.univ.filter
      (fun a => Set.range (C.marking a) ⊆ (U w : Set C.total))).card,
    fun w => ((Finset.univ.filter
      (fun a => Set.range (C.marking a) ⊆ (U w : Set C.total))).orderEmbOfFin rfl).toEmbedding,
    ?_, ?_, ?_⟩
  · intro w x y hxy
    exact (Finset.orderEmbOfFin _ rfl).lt_iff_lt.mpr hxy
  · intro a
    obtain ⟨w, hw⟩ := hside a
    have ha : a ∈ Finset.univ.filter
        (fun a => Set.range (C.marking a) ⊆ (U w : Set C.total)) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ a, hw⟩
    have har : a ∈ Set.range ⇑((Finset.univ.filter
        (fun a => Set.range (C.marking a) ⊆ (U w : Set C.total))).orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_coe.mpr ha
    obtain ⟨b, hb⟩ := har
    exact ⟨w, b, hb⟩
  · intro w b
    have hb := Finset.orderEmbOfFin_mem (Finset.univ.filter
      (fun a => Set.range (C.marking a) ⊆ (U w : Set C.total))) rfl b
    rw [Finset.mem_filter] at hb
    exact hb.2

end HodgeAtoms
