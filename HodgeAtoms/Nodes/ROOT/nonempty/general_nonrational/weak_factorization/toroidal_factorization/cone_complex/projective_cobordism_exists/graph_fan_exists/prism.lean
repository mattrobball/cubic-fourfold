module

public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.Analysis.Normed.Field.Lemmas
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# The prism between a convex piecewise linear function and zero

Let `S` be a family of cones covering the positive orthant of `R → ℝ`, each spanned by members of a
finite family `u`, and let `ψ` be a strictly convex support function of `S`, negative away from zero.
The prism of the points `(v, t)` with `0 ≤ v` and `ψ v ≤ t ≤ 0` is spanned by the graph vectors
`(u a, ψ (u a))` and the vectors `(e_r, 0)`. If the graph vectors get heights which are large
multiples of their coordinate sums, up to a bounded change, then the graph vectors which are tight
for one admissible form lie in one cone of `S`.
-/

public section

namespace HodgeAtoms

open Filter Topology

variable {A R : Type*} [Fintype A] [Fintype R] [DecidableEq R] {u : A → R → ℝ}
  {S : Set (PointedCone ℝ (R → ℝ))} {ψ : (R → ℝ) → ℝ}

/-- The generators of the prism: the graph vectors and the unit vectors at height zero. -/
private abbrev prismGen (u : A → R → ℝ) (ψ : (R → ℝ) → ℝ) : A ⊕ R → (R → ℝ) × ℝ :=
  Sum.elim (fun a => (u a, ψ (u a))) fun r => (Pi.single r 1, 0)

private theorem sum_prismGen (b : A ⊕ R → ℝ) :
    ∑ j, b j • prismGen u ψ j =
      (∑ a, b (.inl a) • u a + fun r => b (.inr r), ∑ a, b (.inl a) * ψ (u a)) := by
  rw [Fintype.sum_sum_type]
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_add, Prod.fst_sum, Prod.fst_sum]
    refine congrArg₂ (· + ·) rfl ?_
    funext r
    simp [Finset.sum_apply, Pi.single_apply]
  · rw [Prod.snd_add, Prod.snd_sum, Prod.snd_sum]
    simp

section

variable (hS : ∀ v : R → ℝ, 0 ≤ v → ∃ σ ∈ S, v ∈ σ)
  (hu : ∀ σ ∈ S, σ = PointedCone.hull ℝ (u '' {a | u a ∈ σ})) (hu0 : ∀ a, 0 ≤ u a)
  (hψ : ∀ σ ∈ S, ∃ m : (R → ℝ) →ₗ[ℝ] ℝ, ∀ v, 0 ≤ v → m v ≤ ψ v ∧ (m v = ψ v ↔ v ∈ σ))
  (hneg : ∀ v, 0 ≤ v → v ≠ 0 → ψ v < 0)

omit [Fintype R] [DecidableEq R] in
include hS hψ in
private theorem support_zero : ψ 0 = 0 := by
  obtain ⟨σ, hσ, h0⟩ := hS 0 le_rfl
  obtain ⟨m, hm⟩ := hψ σ hσ
  rw [← ((hm 0 le_rfl).2).2 h0, map_zero]

omit [DecidableEq R] in
include hS hψ hneg in
private theorem support_nonpos {v : R → ℝ} (hv : 0 ≤ v) : ψ v ≤ 0 := by
  by_cases h : v = 0
  · rw [h, support_zero hS hψ]
  · exact (hneg v hv h).le

omit [Fintype R] [DecidableEq R] in
include hS hu hψ in
/-- Every nonnegative vector is a nonnegative combination of the family on which `ψ` is linear. -/
private theorem exists_graph_decomp {v : R → ℝ} (hv : 0 ≤ v) (hu0 : ∀ a, 0 ≤ u a) :
    ∃ b : A → ℝ, (∀ a, 0 ≤ b a) ∧ ∑ a, b a • u a = v ∧ ∑ a, b a * ψ (u a) = ψ v := by
  obtain ⟨σ, hσ, hvσ⟩ := hS v hv
  obtain ⟨m, hm⟩ := hψ σ hσ
  have h1 := hvσ
  rw [hu σ hσ] at h1
  obtain ⟨b, hb0, hb, hbv⟩ := PointedCone.mem_hull_image_iff_sum.1 h1
  refine ⟨b, hb, hbv, ?_⟩
  rw [← (hm v hv).2.2 hvσ, ← hbv, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]
  by_cases ha : u a ∈ σ
  · rw [(hm _ (hu0 a)).2.2 ha]
  · rw [hb0 a ha, zero_mul, zero_mul]

include hS hu hu0 hψ hneg in
/-- The prism is spanned by the graph vectors and the unit vectors at height zero. -/
theorem hull_prism :
    (PointedCone.hull ℝ (Set.range (Sum.elim (fun a => (u a, ψ (u a))) fun r =>
      ((Pi.single r 1 : R → ℝ), (0 : ℝ)))) : Set ((R → ℝ) × ℝ)) =
      {p | 0 ≤ p.1 ∧ ψ p.1 ≤ p.2 ∧ p.2 ≤ 0} := by
  classical
  ext p
  rw [SetLike.mem_coe, ← Set.image_univ, PointedCone.mem_hull_image_iff_sum]
  constructor
  · rintro ⟨b, -, hb, rfl⟩
    rw [sum_prismGen]
    have h1 : 0 ≤ ∑ a, b (.inl a) • u a :=
      Finset.sum_nonneg fun a _ => smul_nonneg (hb _) (hu0 a)
    have h2 : 0 ≤ fun r => b (.inr r) := fun r => hb _
    refine ⟨add_nonneg h1 h2, ?_, ?_⟩
    · obtain ⟨σ, hσ, hvσ⟩ := hS _ (add_nonneg h1 h2)
      obtain ⟨m, hm⟩ := hψ σ hσ
      change ψ (∑ a, b (.inl a) • u a + fun r => b (.inr r)) ≤ ∑ a, b (.inl a) * ψ (u a)
      rw [← (hm _ (add_nonneg h1 h2)).2.2 hvσ, map_add, map_sum]
      have h3 : m (fun r => b (.inr r)) ≤ 0 :=
        (hm _ h2).1.trans (support_nonpos hS hψ hneg h2)
      have h4 : ∑ a, m (b (.inl a) • u a) ≤ ∑ a, b (.inl a) * ψ (u a) :=
        Finset.sum_le_sum fun a _ => by
          rw [map_smul, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left (hm _ (hu0 a)).1 (hb _)
      linarith
    · exact Finset.sum_nonpos fun a _ =>
        mul_nonpos_of_nonneg_of_nonpos (hb _) (support_nonpos hS hψ hneg (hu0 a))
  · obtain ⟨v, t⟩ := p
    rintro ⟨hv, h1, h2⟩
    change 0 ≤ v at hv
    change ψ v ≤ t at h1
    change t ≤ 0 at h2
    by_cases h0 : v = 0
    · subst h0
      rw [support_zero hS hψ] at h1
      refine ⟨0, fun _ _ => rfl, fun _ => le_rfl, ?_⟩
      rw [le_antisymm h2 h1]
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero]
      rfl
    · have hlt := hneg v hv h0
      obtain ⟨b, hb, hbv, hbψ⟩ := exists_graph_decomp hS hu hψ hv hu0
      have hs0 : 0 ≤ t / ψ v := div_nonneg_of_nonpos h2 hlt.le
      have hs1 : t / ψ v ≤ 1 := (div_le_one_of_neg hlt).2 h1
      refine ⟨Sum.elim (fun a => t / ψ v * b a) fun r => (1 - t / ψ v) * v r,
        fun j hj => absurd (Set.mem_univ j) hj, ?_, ?_⟩
      · rintro (a | r)
        · exact mul_nonneg hs0 (hb a)
        · exact mul_nonneg (sub_nonneg.2 hs1) (hv r)
      · rw [sum_prismGen]
        refine Prod.ext ?_ ?_
        · change ∑ a, (t / ψ v * b a) • u a + (fun r => (1 - t / ψ v) * v r) = v
          simp only [mul_smul]
          rw [← Finset.smul_sum, hbv]
          funext r
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        · change ∑ a, (t / ψ v * b a) * ψ (u a) = t
          simp only [mul_assoc]
          rw [← Finset.mul_sum, hbψ, div_mul_cancel₀ _ hlt.ne]

include hS hu hu0 hψ hneg in
/-- For heights which are large multiples of the coordinate sums of the graph vectors, up to a fixed
change `F`, the graph vectors tight for one admissible form lie in one cone of `S`. -/
theorem eventually_tight_graph_mem (F : A ⊕ R → ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ m : (R → ℝ) × ℝ →ₗ[ℝ] ℝ,
      (∀ a, m (u a, ψ (u a)) ≤ N * ∑ r, u a r + F (.inl a)) →
      (∀ r, m (Pi.single r 1, 0) ≤ F (.inr r)) →
      ∃ σ ∈ S, ∀ a, m (u a, ψ (u a)) = N * ∑ r, u a r + F (.inl a) → u a ∈ σ := by
  classical
  have key : ∀ B : Finset A, (¬ ∃ σ ∈ S, ∀ a ∈ B, u a ∈ σ) →
      ∀ᶠ N : ℕ in atTop, ∀ m : (R → ℝ) × ℝ →ₗ[ℝ] ℝ,
        (∀ a, m (u a, ψ (u a)) ≤ N * ∑ r, u a r + F (.inl a)) →
        (∀ r, m (Pi.single r 1, 0) ≤ F (.inr r)) →
        ¬ ∀ a ∈ B, m (u a, ψ (u a)) = N * ∑ r, u a r + F (.inl a) := by
    intro B hB
    set v : R → ℝ := ∑ a ∈ B, u a with hvdef
    set t : ℝ := ∑ a ∈ B, ψ (u a) with htdef
    have hv : 0 ≤ v := Finset.sum_nonneg fun a _ => hu0 a
    have ht : t ≤ 0 := Finset.sum_nonpos fun a _ => support_nonpos hS hψ hneg (hu0 a)
    have hlt : ψ v < t := by
      obtain ⟨σ, hσ, hvσ⟩ := hS v hv
      obtain ⟨m, hm⟩ := hψ σ hσ
      have hex : ∃ a ∈ B, u a ∉ σ := by
        by_contra hcon
        push Not at hcon
        exact hB ⟨σ, hσ, hcon⟩
      obtain ⟨a, ha, haσ⟩ := hex
      rw [← (hm v hv).2.2 hvσ, hvdef, map_sum, htdef]
      exact Finset.sum_lt_sum (fun a _ => (hm _ (hu0 a)).1)
        ⟨a, ha, lt_of_le_of_ne (hm _ (hu0 a)).1 fun h => haσ ((hm _ (hu0 a)).2.1 h)⟩
    have hψv : ψ v < 0 := hlt.trans_le ht
    have hv0 : v ≠ 0 := fun h => by
      rw [h, support_zero hS hψ] at hψv
      exact lt_irrefl _ hψv
    have hpos : 0 < ∑ r, v r := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun r _ => hv r) fun h => hv0 (funext fun r => ?_)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun r _ => hv r).1 h.symm r (Finset.mem_univ r)
    obtain ⟨b, hb, hbv, hbψ⟩ := exists_graph_decomp hS hu hψ hv hu0
    set s : ℝ := t / ψ v with hsdef
    have hs0 : 0 ≤ s := div_nonneg_of_nonpos ht hψv.le
    have hs1 : s < 1 := (div_lt_one_of_neg hψv).2 hlt
    have hst : s * ψ v = t := div_mul_cancel₀ _ hψv.ne
    set C₁ : ℝ := ∑ a, b a * F (.inl a)
    set C₂ : ℝ := ∑ r, v r * F (.inr r)
    set C₃ : ℝ := ∑ a ∈ B, F (.inl a)
    have hq : 0 < (1 - s) * ∑ r, v r := mul_pos (sub_pos.2 hs1) hpos
    refine (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop
      ((s * C₁ + (1 - s) * C₂ - C₃) / ((1 - s) * ∑ r, v r)))).mono fun N hN m hmA hmR htight => ?_
    rw [div_lt_iff₀ hq] at hN
    have e1 : m (v, ψ v) ≤ N * ∑ r, v r + C₁ := by
      have h1 : (v, ψ v) = ∑ a, b a • (u a, ψ (u a)) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          exact hbv.symm
        · rw [Prod.snd_sum]
          exact hbψ.symm
      have h2 : ∑ r, v r = ∑ a, b a * ∑ r, u a r := by
        rw [← hbv]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_comm
      rw [h1, map_sum, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      rw [map_smul, smul_eq_mul]
      refine (mul_le_mul_of_nonneg_left (hmA a) (hb a)).trans (le_of_eq ?_)
      ring
    have e2 : m (v, 0) ≤ C₂ := by
      have h1 : (v, (0 : ℝ)) = ∑ r, v r • ((Pi.single r 1 : R → ℝ), (0 : ℝ)) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          funext r
          simp [Finset.sum_apply, Pi.single_apply]
        · rw [Prod.snd_sum]
          simp
      rw [h1, map_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [map_smul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hmR r) (hv r)
    have e3 : m (v, t) = N * ∑ r, v r + C₃ := by
      have h1 : (v, t) = ∑ a ∈ B, (u a, ψ (u a)) := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
        · rw [Prod.snd_sum]
      have h2 : ∑ r, v r = ∑ a ∈ B, ∑ r, u a r := by
        rw [hvdef]
        simp only [Finset.sum_apply]
        exact Finset.sum_comm
      rw [h1, map_sum, h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl htight
    have e4 : m (v, t) = s * m (v, ψ v) + (1 - s) * m (v, 0) := by
      rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
      congr 1
      refine Prod.ext ?_ ?_
      · funext r
        change v r = s * v r + (1 - s) * v r
        ring
      · change t = s * ψ v + (1 - s) * 0
        rw [hst, mul_zero, add_zero]
    have e5 := mul_le_mul_of_nonneg_left e1 hs0
    have e6 := mul_le_mul_of_nonneg_left e2 (sub_nonneg.2 hs1.le)
    nlinarith
  have hall : ∀ᶠ N : ℕ in atTop, ∀ B : Finset A, (¬ ∃ σ ∈ S, ∀ a ∈ B, u a ∈ σ) →
      ∀ m : (R → ℝ) × ℝ →ₗ[ℝ] ℝ,
        (∀ a, m (u a, ψ (u a)) ≤ N * ∑ r, u a r + F (.inl a)) →
        (∀ r, m (Pi.single r 1, 0) ≤ F (.inr r)) →
        ¬ ∀ a ∈ B, m (u a, ψ (u a)) = N * ∑ r, u a r + F (.inl a) := by
    refine Filter.eventually_all.2 fun B => ?_
    by_cases hB : ∃ σ ∈ S, ∀ a ∈ B, u a ∈ σ
    · exact Filter.Eventually.of_forall fun N h => absurd hB h
    · exact (key B hB).mono fun N hN _ => hN
  refine hall.mono fun N hN m hmA hmR => ?_
  by_contra hcon
  refine hN (Finset.univ.filter fun a => m (u a, ψ (u a)) = N * ∑ r, u a r + F (.inl a))
    (fun ⟨σ, hσ, h⟩ => hcon ⟨σ, hσ, fun a ha => h a (Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩)⟩)
    m hmA hmR fun a ha => (Finset.mem_filter.1 ha).2

end

end HodgeAtoms
