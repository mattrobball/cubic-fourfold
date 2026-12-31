module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation.minor_pair_of_linearIndependent
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

public section

open Finset Function

namespace HodgeAtoms

/-- Graph defects of a vector relative to an ordering `e` and a matrix `a`:
the four numbers `v (e (inr k)) - ∑ j, a k j * v (e (inl j))`, assembled into one linear map. -/
abbrev graphDefect {K : Type*} [Field K] (e : Fin 2 ⊕ Fin 4 ≃ Fin 6) (a : Fin 4 → Fin 2 → K) :
    (Fin 6 → K) →ₗ[K] (Fin 4 → K) where
  toFun v := fun k => v (e (Sum.inr k)) - ∑ j : Fin 2, a k j * v (e (Sum.inl j))
  map_add' v w := by
    funext k
    have hsum : (∑ j : Fin 2, a k j * (v (e (Sum.inl j)) + w (e (Sum.inl j)))) =
        (∑ j : Fin 2, a k j * v (e (Sum.inl j))) + (∑ j : Fin 2, a k j * w (e (Sum.inl j))) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [Pi.add_apply, hsum]
    ring
  map_smul' c v := by
    funext k
    have hsum : (∑ j : Fin 2, a k j * (c * v (e (Sum.inl j)))) =
        c * (∑ j : Fin 2, a k j * v (e (Sum.inl j))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hsum]
    ring

@[simp] theorem graphDefect_apply {K : Type*} [Field K] (e : Fin 2 ⊕ Fin 4 ≃ Fin 6)
    (a : Fin 4 → Fin 2 → K) (v : Fin 6 → K) (k : Fin 4) :
    graphDefect e a v k = v (e (Sum.inr k)) - ∑ j : Fin 2, a k j * v (e (Sum.inl j)) := rfl

/-- The graph plane of `a` relative to `e`: the vectors whose vertical coordinates
are `a` times the horizontal ones. -/
abbrev graphPlane {K : Type*} [Field K] (e : Fin 2 ⊕ Fin 4 ≃ Fin 6) (a : Fin 4 → Fin 2 → K) :
    Submodule K (Fin 6 → K) :=
  LinearMap.ker (graphDefect e a)

/-- The graph matrix of two adapted vectors: column `j` of row `k` is the `e (inr k)`-coordinate
of the `j`-th adapted vector. -/
def graphMatrix {K : Type*} [Field K] (u'₀ u'₁ : Fin 6 → K) (e : Fin 2 ⊕ Fin 4 ≃ Fin 6) :
    Fin 4 → Fin 2 → K :=
  fun k j => ![u'₀, u'₁] j (e (Sum.inr k))

theorem graph_coordinates_aux
    {K : Type*} [Field K] {p q : Fin 6} (hpq : p < q)
    {u₀ u₁ : Fin 6 → K} (hminor : u₀ p * u₁ q ≠ u₀ q * u₁ p)
    (_h : LinearIndependent K ![u₀, u₁]) :
    ∃ e : Fin 2 ⊕ Fin 4 ≃ Fin 6, ∃ a : Fin 4 → Fin 2 → K,
      Submodule.span K (Set.range ![u₀, u₁]) = graphPlane e a := by
  classical
  have hpq' : p ≠ q := ne_of_lt hpq
  let s : Finset (Fin 6) := {p, q}
  have hs₂ : s.card = 2 := by simp [s, Finset.card_pair hpq']
  have hcard : Fintype.card {a : Fin 6 // ¬ a ∈ s} = 4 := by
    rw [Fintype.card_subtype_compl (· ∈ s), Fintype.card_fin, Fintype.card_coe, hs₂]
  let e₂ : Fin 4 ≃ {a : Fin 6 // ¬ a ∈ s} := Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
  let e₁ : Fin 2 ≃ {a : Fin 6 // a ∈ s} :=
    Equiv.ofBijective ![⟨p, by simp [s]⟩, ⟨q, by simp [s]⟩] (by
      rw [Fintype.bijective_iff_surjective_and_card]
      refine ⟨fun ⟨r, hr⟩ => ?_, ?_⟩
      · rw [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact ⟨0, by simp [Matrix.cons_val_zero]⟩
        · exact ⟨1, by simp [Matrix.cons_val_one]⟩
      · rw [Fintype.card_fin, Fintype.card_coe, hs₂])
  let e : Fin 2 ⊕ Fin 4 ≃ Fin 6 :=
    (e₁.sumCongr e₂).trans (Equiv.sumCompl (· ∈ s))
  have he₀ : e (Sum.inl 0) = p := by
    simp [e, e₁, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumCompl_apply_inl,
      Matrix.cons_val_zero]
  have he₁ : e (Sum.inl 1) = q := by
    simp [e, e₁, Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.sumCompl_apply_inl,
      Matrix.cons_val_one]
  have he_inr : ∀ k : Fin 4, e (Sum.inr k) ∉ s := by
    intro k
    have h1 : e (Sum.inr k) = ((Equiv.sumCompl (· ∈ s)) (Sum.inr (e₂ k)) : Fin 6) := rfl
    rw [h1, Equiv.sumCompl_apply_inr]
    exact (e₂ k).property
  -- determinant and the two adapted vectors
  set det : K := u₀ p * u₁ q - u₀ q * u₁ p with hdet_eq
  have hdet : det ≠ 0 := by rw [hdet_eq]; exact sub_ne_zero.mpr hminor
  let u'₀ : Fin 6 → K := (u₁ q / det) • u₀ - (u₀ q / det) • u₁
  let u'₁ : Fin 6 → K := (-u₁ p / det) • u₀ + (u₀ p / det) • u₁
  have hu'₀p : u'₀ p = 1 := by
    simp only [u'₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hdet]
    rw [hdet_eq]
    ring
  have hu'₀q : u'₀ q = 0 := by
    simp only [u'₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hdet]
    rw [hdet_eq]
    ring
  have hu'₁p : u'₁ p = 0 := by
    simp only [u'₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hdet]
    rw [hdet_eq]
    ring
  have hu'₁q : u'₁ q = 1 := by
    simp only [u'₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hdet]
    rw [hdet_eq]
    ring
  let a : Fin 4 → Fin 2 → K := graphMatrix u'₀ u'₁ e
  have ha0 : ∀ k : Fin 4, a k 0 = u'₀ (e (Sum.inr k)) := fun k => rfl
  have ha1 : ∀ k : Fin 4, a k 1 = u'₁ (e (Sum.inr k)) := fun k => rfl
  refine ⟨e, a, ?_⟩
  have hdefect₀ : ∀ k : Fin 4, graphDefect e a u'₀ k = 0 := by
    intro k
    simp only [graphDefect_apply, Fin.sum_univ_two, ha0, ha1,
      show u'₀ (e (Sum.inl 0)) = 1 from by rw [he₀]; exact hu'₀p,
      show u'₀ (e (Sum.inl 1)) = 0 from by rw [he₁]; exact hu'₀q]
    simp
  have hdefect₁ : ∀ k : Fin 4, graphDefect e a u'₁ k = 0 := by
    intro k
    simp only [graphDefect_apply, Fin.sum_univ_two, ha0, ha1,
      show u'₁ (e (Sum.inl 0)) = 0 from by rw [he₀]; exact hu'₁p,
      show u'₁ (e (Sum.inl 1)) = 1 from by rw [he₁]; exact hu'₁q]
    simp
  -- membership of the adapted vectors
  have hu0mem : u₀ ∈ Set.range ![u₀, u₁] := ⟨0, by simp⟩
  have hu1mem : u₁ ∈ Set.range ![u₀, u₁] := ⟨1, by simp⟩
  have hu'₀ : u'₀ ∈ Submodule.span K (Set.range ![u₀, u₁]) :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hu0mem))
      (Submodule.smul_mem _ _ (Submodule.subset_span hu1mem))
  have hu'₁ : u'₁ ∈ Submodule.span K (Set.range ![u₀, u₁]) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span hu0mem))
      (Submodule.smul_mem _ _ (Submodule.subset_span hu1mem))
  -- recovery identities
  have hu'₀r : ∀ r : Fin 6, u'₀ r = (u₁ q * u₀ r - u₀ q * u₁ r) / det := by
    intro r
    simp only [u'₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hu'₁r : ∀ r : Fin 6, u'₁ r = (-u₁ p * u₀ r + u₀ p * u₁ r) / det := by
    intro r
    simp only [u'₁, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hu₀ : u₀ = u₀ p • u'₀ + u₀ q • u'₁ := by
    funext r
    by_cases hrp : r = p
    · subst hrp; simp [hu'₀p, hu'₁p]
    by_cases hrq : r = q
    · subst hrq; simp [hu'₀q, hu'₁q]
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hu'₀r, hu'₁r]
    field_simp [hdet]
    rw [hdet_eq]
    ring
  have hu₁ : u₁ = u₁ p • u'₀ + u₁ q • u'₁ := by
    funext r
    by_cases hrp : r = p
    · subst hrp; simp [hu'₀p, hu'₁p]
    by_cases hrq : r = q
    · subst hrq; simp [hu'₀q, hu'₁q]
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hu'₀r, hu'₁r]
    field_simp [hdet]
    rw [hdet_eq]
    ring
  have hu₀' : u₀ ∈ Submodule.span K (Set.range ![u'₀, u'₁]) := by
    rw [hu₀]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1)))
  have hu₁' : u₁ ∈ Submodule.span K (Set.range ![u'₀, u'₁]) := by
    rw [hu₁]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 1)))
  -- the spans agree
  have hspan : Submodule.span K (Set.range ![u₀, u₁]) =
      Submodule.span K (Set.range ![u'₀, u'₁]) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro x ⟨j, rfl⟩
      fin_cases j
      · exact hu₀'
      · exact hu₁'
    · rw [Submodule.span_le]
      rintro x ⟨j, rfl⟩
      fin_cases j
      · exact hu'₀
      · exact hu'₁
  -- graphPlane is linear and contains u'₀, u'₁
  have hgraph₀ : u'₀ ∈ graphPlane e a := by
    rw [graphPlane, LinearMap.mem_ker]
    funext k
    exact hdefect₀ k
  have hgraph₁ : u'₁ ∈ graphPlane e a := by
    rw [graphPlane, LinearMap.mem_ker]
    funext k
    exact hdefect₁ k
  have hsub : Submodule.span K (Set.range ![u₀, u₁]) ≤ graphPlane e a := by
    rw [hspan, Submodule.span_le]
    rintro x ⟨j, rfl⟩
    fin_cases j
    · exact hgraph₀
    · exact hgraph₁
  refine hsub.antisymm ?_
  intro v hv
  rw [graphPlane, LinearMap.mem_ker] at hv
  have hdef : ∀ k : Fin 4, v (e (Sum.inr k)) = ∑ j : Fin 2, a k j * v (e (Sum.inl j)) := by
    intro k
    have hk := congrFun hv k
    rw [graphDefect_apply] at hk
    exact sub_eq_zero.mp hk
  have hv_eq : v = v (e (Sum.inl 0)) • u'₀ + v (e (Sum.inl 1)) • u'₁ := by
    funext r
    obtain ⟨sr, rfl⟩ := e.surjective r
    cases sr with
    | inl j =>
      fin_cases j
      · rw [he₀]; simp [he₀, he₁, hu'₀p, hu'₁p]
      · rw [he₁]; simp [he₀, he₁, hu'₀q, hu'₁q]
    | inr k =>
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        hdef k, Fin.sum_univ_two]
      simp only [ha0, ha1]
      ring
  rw [hv_eq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ hu'₀) (Submodule.smul_mem _ _ hu'₁)

/-- If two vectors in `K^6` over a field are linearly independent, there is an ordering of the
coordinates into two horizontal and four vertical ones such that their span is the graph of a
`4`-by-`2` matrix: the vectors whose vertical coordinates are `a` times the horizontal ones. -/
@[blueprint "graph_coordinates"]
theorem graph_coordinates
    {K : Type*} [Field K] {u₀ u₁ : Fin 6 → K} (h : LinearIndependent K ![u₀, u₁]) :
    ∃ e : Fin 2 ⊕ Fin 4 ≃ Fin 6, ∃ a : Fin 4 → Fin 2 → K,
      Submodule.span K (Set.range ![u₀, u₁]) = graphPlane e a := by
  classical
  obtain ⟨i, j, hij, hminor⟩ := minor_pair_of_linearIndependent h
  by_cases hlt : i < j
  · exact graph_coordinates_aux hlt hminor (by assumption)
  · have hlt' : j < i := lt_of_le_of_ne (le_of_not_gt hlt) (fun e => hij e.symm)
    have hminor' : u₀ j * u₁ i ≠ u₀ i * u₁ j := fun he => hminor he.symm
    exact graph_coordinates_aux hlt' hminor' (by assumption)

end HodgeAtoms
