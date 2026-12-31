module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import TauCeti.RingTheory.NovikovSeries.Multiplication

public section

open scoped BigOperators Classical

namespace HodgeAtoms

/-- Infinite double sums in a coordinatewise-closed Novikov graph subalgebra `G`: if each term
`(a δ p, b δ p)` lies in `G`, the inner sums of `b δ` stabilize to `t δ` beyond `T δ`, `x` is
approximated modulo each `F m` by any finite sum containing all terms outside `F m`, and `s` is
the coordinatewise finsum of `t`, then `(x, s) ∈ G`. -/
@[blueprint "ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.graph.sum"]
theorem novikovGraph_sum
    {A : Type} [Ring A] [Algebra ℂ A]
    (F : ℕ → Ideal A)
    {MY σ : Type} [AddCommMonoid MY] (energy : MY →+ ℝ)
    (G : Subalgebra ℂ (A × MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy)))
    (hL : ∀ x s, (∀ (m : ℕ) (I : σ →₀ ℕ) (β : MY), ∃ x' s', (x', s') ∈ G ∧ x - x' ∈ F m ∧
        (MvPowerSeries.coeff I s').coeff β = (MvPowerSeries.coeff I s).coeff β) →
      (x, s) ∈ G)
    {X P : Type}
    (x : A)
    (s : MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (a : X → P → A)
    (b : X → P → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (hab : ∀ δ p, (a δ p, b δ p) ∈ G)
    (t : X → MvPowerSeries σ (TauCeti.NovikovSeries (LaurentSeries ℂ) MY energy))
    (T : X → Finset P)
    (ht : ∀ δ, ∀ T' : Finset P, T δ ⊆ T' → ∑ p ∈ T', b δ p = t δ)
    (hfin : ∀ m, {p : X × P | a p.1 p.2 ∉ F m}.Finite)
    (hx : ∀ (m : ℕ) (U : Finset (X × P)),
        (∀ p, a p.1 p.2 ∉ F m → p ∈ U) → x - ∑ p ∈ U, a p.1 p.2 ∈ F m)
    (hs : ∀ (I : σ →₀ ℕ) (β : MY),
        Function.HasFiniteSupport (fun δ => (MvPowerSeries.coeff I (t δ)).coeff β) ∧
        (MvPowerSeries.coeff I s).coeff β = ∑ᶠ δ, (MvPowerSeries.coeff I (t δ)).coeff β) :
    (x, s) ∈ G := by
  classical
  apply hL x s
  intro m I β
  let Ex : Finset (X × P) := (hfin m).toFinset
  obtain ⟨hsupp, hseq⟩ := hs I β
  let D1 : Finset X := Ex.image Prod.fst ∪ hsupp.toFinset
  let P1 : Finset P := Ex.image Prod.snd ∪ D1.biUnion T
  let U : Finset (X × P) := D1 ×ˢ P1
  refine ⟨∑ p ∈ U, a p.1 p.2, ∑ p ∈ U, b p.1 p.2, ?_, ?_, ?_⟩
  · have hpair : (∑ p ∈ U, a p.1 p.2, ∑ p ∈ U, b p.1 p.2) =
        ∑ p ∈ U, (a p.1 p.2, b p.1 p.2) := by
      have hsum : ∀ s : Finset (X × P),
          (∑ p ∈ s, a p.1 p.2, ∑ p ∈ s, b p.1 p.2) = ∑ p ∈ s, (a p.1 p.2, b p.1 p.2) := by
        intro s
        refine Finset.induction_on s ?_ ?_
        · rfl
        · intro q s hq ih
          rw [Finset.sum_insert hq, Finset.sum_insert hq, Finset.sum_insert hq, ← ih]
          rfl
      exact hsum U
    rw [hpair]
    exact G.sum_mem (fun p _ => hab p.1 p.2)
  · apply hx m U
    intro p hp
    have hpEx : p ∈ Ex := (hfin m).mem_toFinset.mpr hp
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hpEx, rfl⟩)
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hpEx, rfl⟩)
  · have hs' : ∑ p ∈ U, b p.1 p.2 = ∑ δ ∈ D1, t δ := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun δ hδ => ?_)
      apply ht δ P1
      intro q hq
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨δ, hδ, hq⟩)
    rw [hs', map_sum, TauCeti.NovikovSeries.coeff_sum, hseq]
    symm
    apply finsum_eq_sum_of_support_subset
    intro δ hδ
    have hδ' : δ ∈ hsupp.toFinset := hsupp.mem_toFinset.mpr hδ
    exact Finset.mem_coe.mpr (Finset.mem_union_right _ hδ')

end HodgeAtoms
