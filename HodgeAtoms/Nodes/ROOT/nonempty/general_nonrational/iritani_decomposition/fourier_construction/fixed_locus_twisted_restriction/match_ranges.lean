module

public import Mathlib.Topology.Connected.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_ranges

public section
namespace HodgeAtoms

/-- Two closed branch decompositions with the same centre and original
markings agree up to a bijection of slots respecting the label allocation. -/
theorem bigJFixed_match_ranges {X : Type*} {I J L : Type} [TopologicalSpace X] [Finite I] [Finite J]
    (A : Set X) (hA : IsClosed A) (x : L → X)
    (B : I → Set X) (σ : L → I) (C : J → Set X) (τ : L → J)
    (hb : ∀ i, IsClosed (B i)) (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hc : A ∪ (⋃ i, B i) = Set.univ) (hm : ∀ l, x l ∈ B (σ l))
    (ht : ∀ i, IsPreconnected (B i) ∧ (B i ∩ A).Subsingleton ∧
      ((∃ l, σ l = i) ∨ (B i).Infinite))
    (hb' : ∀ i, IsClosed (C i)) (hd' : ∀ i j, i ≠ j → Disjoint (C i) (C j))
    (hc' : A ∪ (⋃ i, C i) = Set.univ) (hm' : ∀ l, x l ∈ C (τ l))
    (ht' : ∀ i, IsPreconnected (C i) ∧ (C i ∩ A).Subsingleton ∧
      ((∃ l, τ l = i) ∨ (C i).Infinite)) :
    ∃ π : I ≃ J, (∀ i, B i = C (π i)) ∧ τ = π ∘ σ := by
  classical
  have meet {U V : Type} (D : U → Set X) (E : V → Set X) (r : L → U) (t : L → V)
      (h : A ∪ (⋃ i, E i) = Set.univ) (h₁ : ∀ l, x l ∈ D (r l)) (h₂ : ∀ l, x l ∈ E (t l))
      (h₃ : ∀ i, IsPreconnected (D i) ∧ (D i ∩ A).Subsingleton ∧
        ((∃ l, r l = i) ∨ (D i).Infinite)) (i : U) :
      ∃ j, (D i ∩ E j).Nonempty := by
    rcases (h₃ i).2.2 with ⟨l,rfl⟩|hi
    · exact ⟨_,x l,h₁ l,h₂ l⟩
    have hn : ¬ D i ⊆ A := fun ha =>
      hi ((h₃ i).2.1.finite.subset fun _ hy => ⟨hy,ha hy⟩)
    obtain ⟨y,hy,hn⟩ := Set.not_subset.mp hn
    have hy' : y ∈ A ∪ (⋃ i, E i) := h.symm ▸ Set.mem_univ y
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (hy'.resolve_left hn)
    exact ⟨j,y,hy,hj⟩
  choose p hp using meet B C σ τ hc' hm hm' ht
  choose q hq using meet C B τ σ hc hm' hm ht'
  have eq (i j) (h : (B i ∩ C j).Nonempty) : B i = C j := by
    obtain ⟨y,hy,hz⟩ := h
    exact Set.Subset.antisymm
      (bigJFixed_branch_ranges A _ C hA (ht i).1 (ht i).2.1 hb' hd' hc' j y hy hz)
      (bigJFixed_branch_ranges A _ B hA (ht' j).1 (ht' j).2.1 hb hd hc i y hz hy)
  have ep (i) := eq i (p i) (hp i)
  have eq' (j) : C j = B (q j) := (eq _ _ (Set.inter_comm _ _ ▸ hq j)).symm
  have left : Function.LeftInverse q p := by
    intro i
    obtain ⟨y,hy,hz⟩ := hp i
    exact Classical.byContradiction fun hn => Set.disjoint_left.mp (hd _ _ hn) (eq' _ ▸ hz) hy
  have right : Function.RightInverse q p := by
    intro j
    obtain ⟨y,hy,hz⟩ := hq j
    exact Classical.byContradiction fun hn => Set.disjoint_left.mp (hd' _ _ hn) (ep _ ▸ hz) hy
  refine ⟨⟨p,q,left,right⟩,ep,?_⟩
  funext l
  change τ l = p (σ l)
  exact Classical.byContradiction fun hn => Set.disjoint_left.mp (hd' _ _ hn) (hm' l) (ep _ ▸ hm l)

end HodgeAtoms
