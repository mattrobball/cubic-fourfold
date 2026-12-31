module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_vertex_sum

public section
namespace HodgeAtoms
open Finset
open scoped Classical

/-- No stable index has arity at most one and degree zero, so the unstable pair
never occurs on the left. -/
theorem bigJFixed_collect_unstable_left {Γ : Type} [AddCommMonoid Γ] {m₀ : ℕ} {d₀ : Γ}
    (hm : m₀ ≤ 1) (hd : d₀ = 0) {W : Finset (Σ m : ℕ, Γ × (Fin m → ℕ))}
    (hW : ∀ x ∈ W, ¬ (x.1 = 0 ∧ x.2.1 = 0) ∧ ¬ (x.1 = 1 ∧ x.2.1 = 0))
    (x : Σ m : ℕ, Γ × (Fin m → ℕ)) (hxW : x ∈ W) : (x.1, x.2.1) ≠ (m₀, d₀) := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.mk.injEq .. |>.mp h
  rw [hd] at h2
  rcases (by omega : m₀ = 0 ∨ m₀ = 1) with rfl | rfl
  · exact (hW x hxW).1 ⟨h1, h2⟩
  · exact (hW x hxW).2 ⟨h1, h2⟩

/-- In the unstable case no stable central vertex and allocation has the unstable grade:
the degree sum being zero forces every leg degree and the embedded centre class to vanish,
while every allocated branch then contributes at least one mark. -/
theorem bigJFixed_collect_unstable_right {Γ Centre : Type} [AddCommMonoid Γ] [AddCommMonoid Centre]
    {q : ℕ} (emb : Centre →+ Γ) (counts : Fin (q + 1) → ℕ) (legs : Fin (q + 1) → Γ)
    (hlast : counts (Fin.last q) = 1)
    (hbranch : ∀ u : Fin q, counts u.castSucc ≠ 0 ∨ legs u.castSucc ≠ 0)
    (hadd0 : ∀ a b : Γ, a + b = 0 → a = 0 ∧ b = 0)
    (hsum0 : ∀ (s : ℕ) (f : Fin s → Γ), ∑ i, f i = 0 → ∀ i, f i = 0)
    (hemb : ∀ e : Centre, emb e = 0 → e = 0)
    {m₀ : ℕ} (hm : m₀ ≤ 1) {s : ℕ} (e : Centre) (h : Fin s → Fin (q + 1))
    (hstable : ¬ (s = 0 ∧ e = 0) ∧ ¬ (s = 1 ∧ e = 0)) :
    ((∑ l, counts (h l)), emb e + ∑ l, legs (h l)) ≠ (m₀, 0) := by
  intro heq
  obtain ⟨hc, hd⟩ := Prod.mk.injEq .. |>.mp heq
  have hdeg := (hadd0 _ _ hd)
  have he0 : e = 0 := hemb e hdeg.1
  have hlegs : ∀ l, legs (h l) = 0 := hsum0 s (fun l => legs (h l)) hdeg.2
  have hpos : ∀ l, 1 ≤ counts (h l) := by
    intro l
    by_cases hl : h l = Fin.last q
    · rw [hl, hlast]
    · have hu := hbranch ((h l).castPred hl)
      rw [Fin.castSucc_castPred] at hu
      rcases hu with h1 | h1
      · omega
      · exact absurd (hlegs l) h1
  have hge : s ≤ ∑ l, counts (h l) := by
    have : ∑ _l : Fin s, 1 ≤ ∑ l, counts (h l) :=
      Finset.sum_le_sum fun l _ => hpos l
    simpa using this
  rw [hc] at hge
  rcases (by omega : s = 0 ∨ s = 1) with hs | hs
  · exact hstable.1 ⟨hs, he0⟩
  · exact hstable.2 ⟨hs, he0⟩

/-- The leg degree assigned by an allocation: zero for the free slot, the degree of the
attached branch otherwise. -/
def bigJFixed_collect_legDeg {Γ : Type} [AddCommMonoid Γ] {q : ℕ}
    (ix : Fin q → Σ m : ℕ, Γ × (Fin m → ℕ)) {s : ℕ} (h : Fin s → Fin (q + 1)) :
    Fin s → Γ :=
  fun i => if hh : h i = Fin.last q then 0 else (ix ((h i).castPred hh)).2.1

/-- Padding the finite supports: extending the vertex finset by all central vertices of the
graph finset, and the graph finset by all allocation graphs over the extended vertices,
closes both under the passage between graphs and their central vertices. -/
theorem bigJFixed_collect_padding {Centre Γ ν : Type} [AddCommMonoid Centre] [AddCommMonoid Γ]
    [Fintype ν] {m₀ q : ℕ} (ix : Fin q → Σ m : ℕ, Γ × (Fin m → ℕ)) (counts : Fin (q + 1) → ℕ)
    (j : ℕ)
    (R : Finset (Σ s : ℕ, Centre × (Fin s → ℕ) × ν × ℕ))
    (L : Finset (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m₀ → Fin s) × (Fin s → Γ))) :
    ∃ (R' : Finset (Σ s : ℕ, Centre × (Fin s → ℕ) × ν × ℕ))
      (L' : Finset (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m₀ → Fin s) × (Fin s → Γ))),
      R ⊆ R' ∧ L ⊆ L' ∧
      (∀ g ∈ L', ∀ r : ν, (⟨g.1, g.2.1, g.2.2.1, r, j⟩ :
        (Σ s : ℕ, Centre × (Fin s → ℕ) × ν × ℕ)) ∈ R') ∧
      (∀ v ∈ R', ∀ (h : Fin v.1 → Fin (q + 1)) (σ : Fin m₀ → Fin v.1),
        (∀ l, #{a | σ a = l} = counts (h l)) →
        (⟨v.1, v.2.1, v.2.2.1, σ, bigJFixed_collect_legDeg ix h⟩ :
          (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m₀ → Fin s) × (Fin s → Γ))) ∈ L') := by
  classical
  let vertOf : (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m₀ → Fin s) × (Fin s → Γ)) → ν →
      (Σ s : ℕ, Centre × (Fin s → ℕ) × ν × ℕ) :=
    fun g r => ⟨g.1, g.2.1, g.2.2.1, r, j⟩
  let graphOf : ∀ v : (Σ s : ℕ, Centre × (Fin s → ℕ) × ν × ℕ),
      (Fin v.1 → Fin (q + 1)) → (Fin m₀ → Fin v.1) →
      (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m₀ → Fin s) × (Fin s → Γ)) :=
    fun v h σ => ⟨v.1, v.2.1, v.2.2.1, σ, bigJFixed_collect_legDeg ix h⟩
  let R₁ := R ∪ (L ×ˢ Finset.univ).image (fun gr => vertOf gr.1 gr.2)
  let L' := L ∪ R₁.biUnion (fun v =>
    (Finset.univ : Finset (Fin v.1 → Fin (q + 1))).biUnion (fun h =>
      (Finset.univ.filter (fun σ : Fin m₀ → Fin v.1 =>
        ∀ l, #{a | σ a = l} = counts (h l))).image (graphOf v h)))
  let R' := R₁ ∪ (L' ×ˢ Finset.univ).image (fun gr => vertOf gr.1 gr.2)
  refine ⟨R', L', Finset.subset_union_left.trans Finset.subset_union_left,
    Finset.subset_union_left, ?_, ?_⟩
  · intro g hg r
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(g, r), Finset.mem_product.mpr ⟨hg, Finset.mem_univ r⟩, rfl⟩)
  · intro v hv h σ hσ
    have hgmem : ∀ (v₀ : (Σ s : ℕ, Centre × (Fin s → ℕ) × ν × ℕ)) (hv₀ : v₀ ∈ R₁)
        (h₀ : Fin v₀.1 → Fin (q + 1)) (σ₀ : Fin m₀ → Fin v₀.1)
        (hσ₀ : ∀ l, #{a | σ₀ a = l} = counts (h₀ l)),
        graphOf v₀ h₀ σ₀ ∈ L' := by
      intro v₀ hv₀ h₀ σ₀ hσ₀
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v₀, hv₀,
        Finset.mem_biUnion.mpr ⟨h₀, Finset.mem_univ h₀,
          Finset.mem_image.mpr ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ σ₀, hσ₀⟩, rfl⟩⟩⟩)
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · exact hgmem v hv1 h σ hσ
    · obtain ⟨⟨g, r⟩, hg, hvg⟩ := Finset.mem_image.mp hv2
      obtain ⟨hgL, -⟩ := Finset.mem_product.mp hg
      subst v
      obtain ⟨sg, eg, tg, σg, dg⟩ := g
      rcases Finset.mem_union.mp hgL with hgL1 | hgL2
      · have hv1 : vertOf ⟨sg, eg, tg, σg, dg⟩ r ∈ R₁ :=
          Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨(⟨sg, eg, tg, σg, dg⟩, r), Finset.mem_product.mpr ⟨hgL1, Finset.mem_univ r⟩, rfl⟩)
        exact hgmem _ hv1 h σ hσ
      · rw [Finset.mem_biUnion] at hgL2
        obtain ⟨v₀, hv₀, hg2⟩ := hgL2
        rw [Finset.mem_biUnion] at hg2
        obtain ⟨h₀, -, hg3⟩ := hg2
        obtain ⟨σ₀, hσ₀, hg0⟩ := Finset.mem_image.mp hg3
        obtain ⟨s₀, e₀, t₀, r₁, j₁⟩ := v₀
        change (⟨s₀, (e₀, t₀, σ₀, bigJFixed_collect_legDeg ix h₀)⟩ :
          (Σ s : ℕ, Centre × (Fin s → ℕ) × (Fin m₀ → Fin s) × (Fin s → Γ))) =
          ⟨sg, (eg, tg, σg, dg)⟩ at hg0
        cases hg0
        exact hgmem _ hv₀ h σ hσ

end HodgeAtoms
