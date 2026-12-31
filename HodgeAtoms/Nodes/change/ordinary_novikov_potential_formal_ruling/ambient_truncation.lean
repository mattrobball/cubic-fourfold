module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.word_extension
public import Mathlib.Data.Finsupp.Weight
import TauCeti.Data.Finsupp.Multiset

public section
namespace HodgeAtoms.FormalRuling

variable {X : Type*} [DecidableEq X]

/-- Multiplicities of words of length m are exactly the degree m exponents
supported on the alphabet. -/
theorem mem_ambient_word_exponents (s : Finset X) (m : ℕ) (μ : X →₀ ℕ) :
    μ ∈ ((Finset.univ : Finset (Fin m → ↥s)).image
        (fun w => ∑ i : Fin m, Finsupp.single (w i) 1)).image
          (Finsupp.embDomain (Function.Embedding.subtype (· ∈ s))) ↔
      μ.support ⊆ s ∧ μ.degree = m := by
  let e : ↥s ↪ X := Function.Embedding.subtype (· ∈ s)
  have hd (ν : ↥s →₀ ℕ) : (ν.embDomain e).degree = ν.degree := by
    rw [Finsupp.embDomain_eq_mapDomain, Finsupp.degree_mapDomain]
  have hmem (ν : ↥s →₀ ℕ) :
      ν ∈ (Finset.univ : Finset (Fin m → ↥s)).image
        (fun w => ∑ i : Fin m, Finsupp.single (w i) 1) ↔ ν.degree = m := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and,
      Finsupp.exists_sum_single_eq_iff, Fintype.card_fin]
  rw [Finset.mem_image]
  constructor
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨?_, (hd ν).trans ((hmem ν).mp hν)⟩
    rw [Finsupp.support_embDomain]
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact y.property
  · rintro ⟨hs, hm⟩
    obtain ⟨ν, rfl⟩ := (Finsupp.mem_range_embDomain_iff e μ).mpr
      (fun x hx => ⟨⟨x, hs hx⟩, rfl⟩)
    exact ⟨ν, (hmem ν).mpr ((hd ν).symm.trans hm), rfl⟩

/-- Group an open-ideal reduction by word length, counting each multiplicity
vector just once even when several orders give it. -/
theorem ambient_word_sum_mod_open {A : Type*} [Ring A] [TopologicalSpace A] [ContinuousSub A]
    {f : (X →₀ ℕ) → A} {x : A} (hx : HasSum f x)
    (J : Ideal A) [J.IsTwoSided] (ho : IsOpen (J : Set A))
    (s : Finset X) (K : ℕ)
    (hs : ∀ μ, f μ ∉ J → μ.support ⊆ s ∧ μ.degree ≤ K) :
    Ideal.Quotient.mk J x =
      ∑ m ∈ Finset.range (K + 1),
        ∑ μ ∈ ((Finset.univ : Finset (Fin m → ↥s)).image
          (fun w => ∑ i : Fin m, Finsupp.single (w i) 1)).image
            (Finsupp.embDomain (Function.Embedding.subtype (· ∈ s))),
          Ideal.Quotient.mk J (f μ) := by
  rw [← Finset.sum_biUnion]
  · apply hasSum_mod_open hx J ho
    intro μ hμ
    by_contra hn
    obtain ⟨hu, hd⟩ := hs μ hn
    exact hμ (Finset.mem_biUnion.mpr ⟨μ.degree, Finset.mem_range.mpr (by omega),
      (mem_ambient_word_exponents s _ μ).mpr ⟨hu, rfl⟩⟩)
  · intro m _ n _ hne
    apply Finset.disjoint_left.mpr
    intro μ hm hn
    exact hne (((mem_ambient_word_exponents s m μ).mp hm).2.symm.trans
      ((mem_ambient_word_exponents s n μ).mp hn).2)

end HodgeAtoms.FormalRuling
