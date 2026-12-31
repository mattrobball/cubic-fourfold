module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision
public import Mathlib.Geometry.Convex.Cone.Simplicial
import Mathlib.Geometry.Convex.Cone.Face.Basic
import TauCeti.Geometry.Convex.Cone.Face.Finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.api

/-!
# One-fan rational star subdivision: support and simpliciality

The one-fan step of star_preserves_cobordism: for a single simplicial fan, the rational
star subdivision at a nonzero vector in the relative interior of a cone has the same
support and simplicial cones. Step (1) of the parent sketch, for one fan only.
-/

public section

namespace HodgeAtoms

open PointedCone

/-- Representations of a point of the conic hull of a linearly independent set, as
nonnegative combinations, are unique. -/
theorem eq_of_sum_eq_of_linearIndepOn {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : Set V} (hs : LinearIndepOn ℝ id s) {c₁ c₂ : V →₀ ℝ}
    (h₁ : ↑c₁.support ⊆ s) (h₂ : ↑c₂.support ⊆ s)
    (hsum : c₁.sum (fun m r => r • m) = c₂.sum (fun m r => r • m)) : c₁ = c₂ := by
  have hsupp : c₁ - c₂ ∈ Finsupp.supported ℝ ℝ s := by
    rw [Finsupp.mem_supported]
    intro w hw
    have hwne : (c₁ - c₂) w ≠ 0 := Finsupp.mem_support_iff.mp hw
    rw [Finsupp.sub_apply, sub_ne_zero] at hwne
    by_cases h : c₁ w ≠ 0
    · exact h₁ (Finsupp.mem_support_iff.mpr h)
    · exact h₂ (Finsupp.mem_support_iff.mpr (fun h2 => hwne (by rw [not_ne_iff.mp h, h2])))
  have hlc : (Finsupp.linearCombination ℝ id) (c₁ - c₂) = 0 := by
    rw [map_sub]
    simp only [Finsupp.linearCombination_apply, id_eq]
    rw [hsum, sub_self]
  have := (linearIndepOn_iff.mp hs) (c₁ - c₂) hsupp hlc
  exact sub_eq_zero.mp this

/-- The conic hull of a subset of a linearly independent generating set is a face of the
conic hull of the whole set. -/
theorem isFaceOf_hull_of_subset {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s t : Set V} (hs : LinearIndepOn ℝ id s) (hts : t ⊆ s) :
    (PointedCone.hull ℝ t).IsFaceOf (PointedCone.hull ℝ s) := by
  refine ⟨?_, ?_⟩
  · exact Submodule.span_le.mpr fun w hw => subset_hull (hts hw)
  · intro x y a hx hy ha hmem
    obtain ⟨cx, hcxsupp, hcxpos, hcxsum⟩ := mem_hull_set.mp hx
    obtain ⟨cy, hcysupp, hcypos, hcysum⟩ := mem_hull_set.mp hy
    obtain ⟨d, hdsupp, hdpos, hdsum⟩ := mem_hull_set.mp hmem
    have huniq : a • cx + cy = d := by
      apply eq_of_sum_eq_of_linearIndepOn hs
      · intro w hw
        have hwne : (a • cx + cy) w ≠ 0 := Finsupp.mem_support_iff.mp hw
        have hne : a * cx w + cy w ≠ 0 := by
          simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using hwne
        by_cases h : cx w ≠ 0
        · exact hcxsupp (Finsupp.mem_support_iff.mpr h)
        · exact hcysupp (Finsupp.mem_support_iff.mpr (fun hcy => hne (by rw [not_ne_iff.mp h, hcy, mul_zero, add_zero])))
      · exact fun w hw => hts (hdsupp hw)
      · have h1 : (a • cx + cy).sum (fun m r => r • m) = a • x + y := by
          have h2 : (Finsupp.linearCombination ℝ id) (a • cx + cy) = a • x + y := by
            rw [map_add, map_smul]
            simp only [Finsupp.linearCombination_apply, id_eq]
            rw [hcxsum, hcysum]
          simpa [Finsupp.linearCombination_apply] using h2
        rw [h1, hdsum]
    rw [mem_hull_set]
    refine ⟨cx, ?_, hcxpos, hcxsum⟩
    intro w hw
    have hwne : cx w ≠ 0 := Finsupp.mem_support_iff.mp hw
    by_contra hwt
    have hdw : d w = 0 := by
      by_contra hd
      exact hwt (hdsupp (Finsupp.mem_support_iff.mpr hd))
    have hcoord := congrFun (congrArg DFunLike.coe huniq) w
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hcoord
    rw [hdw] at hcoord
    have hcx0 : 0 < cx w := lt_of_le_of_ne (hcxpos w) (Ne.symm hwne)
    have : 0 < a * cx w := mul_pos ha hcx0
    have : 0 ≤ cy w := hcypos w
    linarith

/-- One-fan step: if `Φ'` is the rational star subdivision of the simplicial fan `Φ`
at a nonzero vector `v` in the relative interior of a cone `σ`, then `Φ'` has the same
support as `Φ` and every cone of `Φ'` is simplicial. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_fan_support_simplicial"]
theorem starFan_support_simplicial {N V : Type*} [AddCommGroup N] [AddCommGroup V]
    [Module ℝ V] {i : N →+ V} {Φ Φ' : TauCeti.Toric.Fan i} {σ : PointedCone ℝ V} {v : V}
    (h : IsFanRationalStarSubdivision Φ Φ' σ v) (hv : v ≠ 0)
    (hsim : ∀ τ ∈ Φ.cones, τ.IsSimplicial) :
    Φ'.support = Φ.support ∧ ∀ κ ∈ Φ'.cones, κ.IsSimplicial := by
  classical
  obtain ⟨hσmem, hvσ, hvrel, -, -, hcones⟩ := isFanRationalStarSubdivision_iff.mp h
  -- For an old cone `τ` containing `σ`, choose generators of `τ` and coordinates of
  -- `v` over the generators of `σ`; every such coordinate is positive.
  have key : ∀ (τ : PointedCone ℝ V), τ ∈ Φ.cones → σ ≤ τ →
      ∃ (s : Set V), s.Finite ∧ LinearIndepOn ℝ id s ∧ PointedCone.hull ℝ s = τ ∧
        σ = PointedCone.hull ℝ (s ∩ (σ : Set V)) ∧
        ∃ α : V →₀ ℝ, ↑α.support ⊆ s ∩ (σ : Set V) ∧ (∀ w, 0 ≤ α w) ∧
          α.sum (fun m r => r • m) = v ∧ ∀ u ∈ s ∩ (σ : Set V), 0 < α u := by
    intro τ hτΦ hστ
    obtain ⟨s, hsfin, hsli, hτeq⟩ := hsim τ hτΦ
    have hσface : σ.IsFaceOf τ := Φ.isFaceOf_of_le hτΦ hσmem hστ
    have hσface' : σ.IsFaceOf (PointedCone.hull ℝ s) := by
      have h1 := hσface
      rwa [← hτeq] at h1
    have hσeq : σ = PointedCone.hull ℝ (s ∩ (σ : Set V)) :=
      hσface'.eq_hull_inter_of_eq_hull rfl
    obtain ⟨α, hαsupp, hαpos, hαsum⟩ := mem_hull_set.mp
      (show v ∈ PointedCone.hull ℝ (s ∩ (σ : Set V)) from by rwa [← hσeq])
    refine ⟨s, hsfin, hsli, hτeq, hσeq, α, hαsupp, hαpos, hαsum, ?_⟩
    intro u hu
    by_contra hnot
    have hαu : α u = 0 := le_antisymm (le_of_not_gt hnot) (hαpos u)
    have hli : LinearIndepOn ℝ id (s ∩ (σ : Set V)) := by
      rw [linearIndepOn_iff] at hsli ⊢
      intro l hl hlc
      apply hsli l _ hlc
      rw [Finsupp.mem_supported] at hl ⊢
      exact hl.trans Set.inter_subset_left
    have hface0 : (PointedCone.hull ℝ ((s ∩ (σ : Set V)) \ {u})).IsFaceOf σ := by
      have h1 := isFaceOf_hull_of_subset (t := (s ∩ (σ : Set V)) \ {u}) hli Set.sdiff_subset
      rwa [← hσeq] at h1
    have hvγ₀ : v ∈ PointedCone.hull ℝ ((s ∩ (σ : Set V)) \ {u}) := by
      rw [mem_hull_set]
      refine ⟨α, ?_, hαpos, hαsum⟩
      intro w hw
      have hwne : α w ≠ 0 := Finsupp.mem_support_iff.mp hw
      have hws : w ∈ s ∩ (σ : Set V) := hαsupp hw
      refine ⟨hws, ?_⟩
      rw [Set.mem_singleton_iff]
      intro hwu
      subst hwu
      exact hwne hαu
    have hne0 : PointedCone.hull ℝ ((s ∩ (σ : Set V)) \ {u}) ≠ σ := by
      intro heq
      have huσ : u ∈ σ := by
        have h1 : u ∈ PointedCone.hull ℝ (s ∩ (σ : Set V)) := subset_hull hu
        rwa [← hσeq] at h1
      have huγ₀ : u ∈ PointedCone.hull ℝ ((s ∩ (σ : Set V)) \ {u}) := by
        rw [heq]
        exact huσ
      obtain ⟨d, hdsupp, -, hdsum⟩ := mem_hull_set.mp huγ₀
      have hsingle : Finsupp.single u (1 : ℝ) = d := by
        apply eq_of_sum_eq_of_linearIndepOn hsli
        · intro w hw
          have hwne : (Finsupp.single u (1 : ℝ)) w ≠ 0 := Finsupp.mem_support_iff.mp hw
          have hwu : w = u := by
            by_contra hne
            apply hwne
            rw [Finsupp.single_apply, if_neg (Ne.symm hne)]
          subst hwu
          exact hu.1
        · exact fun w hw => (hdsupp hw).1.1
        · rw [hdsum, Finsupp.sum_single_index (by simp), one_smul]
      have hdu : d u = 0 := Finsupp.notMem_support_iff.mp
        fun hw => (hdsupp hw).2 (Set.mem_singleton_iff.mpr rfl)
      have hcoord := congrFun (congrArg DFunLike.coe hsingle) u
      rw [Finsupp.single_eq_same, hdu] at hcoord
      exact one_ne_zero hcoord
    exact hvrel _ hface0 hne0 hvγ₀
  -- A new cone `γ ⊔ ℝ≥0 v` is simplicial: the generators of `γ` together with `v`
  -- are linearly independent.
  have hnew_simp : ∀ {τ γ : PointedCone ℝ V}, τ ∈ Φ.cones → σ ≤ τ →
      γ.IsFaceOf τ → ¬ σ ≤ γ → (γ ⊔ PointedCone.hull ℝ {v}).IsSimplicial := by
    intro τ γ hτΦ hστ hγface hσγ
    obtain ⟨s, hsfin, hsli, hτeq, hσeq, α, hαsupp, hαpos, hαsum, hαpos'⟩ :=
      key τ hτΦ hστ
    have hγface' : γ.IsFaceOf (PointedCone.hull ℝ s) := by
      have h1 := hγface
      rwa [← hτeq] at h1
    have hγeq : γ = PointedCone.hull ℝ (s ∩ (γ : Set V)) :=
      hγface'.eq_hull_inter_of_eq_hull rfl
    obtain ⟨u₀, hu₀, hu₀γ⟩ : ∃ u ∈ s ∩ (σ : Set V), u ∉ γ := by
      by_contra hcon
      push_neg at hcon
      apply hσγ
      rw [hσeq]
      exact Submodule.span_le.mpr hcon
    refine ⟨(s ∩ (γ : Set V)) ∪ {v},
      (hsfin.subset Set.inter_subset_left).union (Set.finite_singleton v), ?_, ?_⟩
    · rw [linearIndepOn_iff]
      intro l hl hlc
      have hlsupp : ↑l.support ⊆ (s ∩ (γ : Set V)) ∪ {v} :=
        (Finsupp.mem_supported (R := ℝ) l).mp hl
      have hsplit : l.erase v + Finsupp.single v (l v) = l := by
        ext w
        by_cases hw : w = v
        · subst hw
          simp [Finsupp.erase_apply]
        · simp [Finsupp.erase_apply, hw, Ne.symm hw]
      have herase : (Finsupp.linearCombination ℝ id) (l.erase v) = -((l v) • v) := by
        have h2 : (Finsupp.linearCombination ℝ id) (l.erase v) + (l v) • v = 0 := by
          have h3 := congrArg (Finsupp.linearCombination ℝ id) hsplit
          simp only [map_add, Finsupp.linearCombination_single, id_eq] at h3
          rwa [hlc] at h3
        exact eq_neg_of_add_eq_zero_left h2
      have hl'0 : l.erase v + (l v) • α = 0 := by
        apply (linearIndepOn_iff.mp hsli) _ _ _
        · rw [Finsupp.mem_supported]
          intro w hw
          have hwne : (l.erase v + (l v) • α) w ≠ 0 := Finsupp.mem_support_iff.mp hw
          rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hwne
          by_cases h1 : (l.erase v) w ≠ 0
          · by_cases hwv : w = v
            · subst hwv
              simp [Finsupp.erase_apply] at h1
            · have hlw : l w ≠ 0 := by
                simpa [Finsupp.erase_apply, hwv] using h1
              have hmem := hlsupp (Finsupp.mem_support_iff.mpr hlw)
              rcases hmem with h | h
              · exact h.1
              · exact absurd (Set.mem_singleton_iff.mp h) hwv
          · have hαw : α w ≠ 0 := fun hα0 =>
              hwne (by rw [not_ne_iff.mp h1, hα0]; simp)
            exact (hαsupp (Finsupp.mem_support_iff.mpr hαw)).1
        · rw [map_add, map_smul, herase]
          have hαlc : (Finsupp.linearCombination ℝ id) α = v := by
            simp only [Finsupp.linearCombination_apply, id_eq]
            exact hαsum
          rw [hαlc]
          simp
      have hb0 : l v = 0 := by
        have hcoord := congrFun (congrArg DFunLike.coe hl'0) u₀
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.zero_apply] at hcoord
        have herase0 : (l.erase v) u₀ = 0 := by
          by_cases h : u₀ = v
          · subst h
            simp [Finsupp.erase_apply]
          · have hlu : l u₀ = 0 := by
              by_contra hne
              have hmem := hlsupp (Finsupp.mem_support_iff.mpr hne)
              rcases hmem with h' | h'
              · exact hu₀γ h'.2
              · exact h (Set.mem_singleton_iff.mp h')
            simp [Finsupp.erase_apply, h, hlu]
        rw [herase0, zero_add] at hcoord
        rcases mul_eq_zero.mp hcoord with h | h
        · exact h
        · exact absurd h (ne_of_gt (hαpos' u₀ hu₀))
      rw [hb0] at hl'0 hsplit
      simp at hl'0
      rw [← hsplit, hl'0]
      simp
    · conv_rhs => rw [hγeq]
      exact Submodule.span_union _ _
  -- Support equality: new cones lie in old cones, and every old cone through `σ`
  -- is covered by the new cones over its faces not containing `σ`.
  have hsupp_eq : Φ'.support = Φ.support := by
    ext x
    constructor
    · intro hx
      obtain ⟨κ, hκ, hxκ⟩ := Φ'.mem_support.mp hx
      rw [hcones hv] at hκ
      rcases hκ with ⟨hκΦ, -⟩ | ⟨τ, hτΦ, hστ, γ, hγface, -, rfl⟩
      · exact Φ.mem_support.mpr ⟨κ, hκΦ, hxκ⟩
      · apply Φ.mem_support.mpr ⟨τ, hτΦ, ?_⟩
        exact (sup_le hγface.le
          (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hστ hvσ)))) hxκ
    · intro hx
      obtain ⟨τ, hτΦ, hxτ⟩ := Φ.mem_support.mp hx
      by_cases hστ : σ ≤ τ
      · obtain ⟨s, hsfin, hsli, hτeq, hσeq, α, hαsupp, hαpos, hαsum, hαpos'⟩ :=
          key τ hτΦ hστ
        have hxτ' : x ∈ PointedCone.hull ℝ s := by
          rw [hτeq]
          exact hxτ
        obtain ⟨ξ, hξsupp, hξpos, hξsum⟩ := mem_hull_set.mp hxτ'
        have hI : (s ∩ (σ : Set V)).Finite := hsfin.subset Set.inter_subset_left
        have hIne : ∃ w, w ∈ s ∩ (σ : Set V) := by
          by_contra hcon
          push_neg at hcon
          apply hv
          rw [← hαsum]
          have hα0 : α = 0 := by
            ext w
            by_cases hw : α w = 0
            · simp [hw]
            · exact absurd (hαsupp (Finsupp.mem_support_iff.mpr hw)) (hcon w)
          rw [hα0]
          simp
        obtain ⟨t, ht_eq⟩ : ∃ t : ℝ,
            t = (hI.toFinset.image fun w => ξ w / α w).min'
              (Finset.image_nonempty.mpr
                ⟨hIne.choose, (Set.Finite.mem_toFinset hI).mpr hIne.choose_spec⟩) :=
          ⟨_, rfl⟩
        have ht_nonneg : 0 ≤ t := by
          have hmem : t ∈ hI.toFinset.image fun w => ξ w / α w := by
            rw [ht_eq]
            exact Finset.min'_mem _ _
          obtain ⟨w, -, hwt⟩ := Finset.mem_image.mp hmem
          rw [← hwt]
          exact div_nonneg (hξpos w) (hαpos w)
        obtain ⟨u₀, hu₀I, hu₀t⟩ : ∃ u₀ ∈ hI.toFinset, ξ u₀ / α u₀ = t := by
          have hmem : t ∈ hI.toFinset.image fun w => ξ w / α w := by
            rw [ht_eq]
            exact Finset.min'_mem _ _
          obtain ⟨w, hwI, hwt⟩ := Finset.mem_image.mp hmem
          exact ⟨w, hwI, hwt⟩
        have hu₀ : u₀ ∈ s ∩ (σ : Set V) := (Set.Finite.mem_toFinset hI).mp hu₀I
        have ht_le : ∀ w ∈ s ∩ (σ : Set V), t * α w ≤ ξ w := by
          intro w hw
          have hαw : 0 < α w := hαpos' w hw
          have hle : t ≤ ξ w / α w := by
            rw [ht_eq]
            apply Finset.min'_le
            exact Finset.mem_image.mpr
              ⟨w, (Set.Finite.mem_toFinset hI).mpr hw, rfl⟩
          exact (le_div_iff₀ hαw).mp hle
        have hcoord₀ : (ξ - t • α) u₀ = 0 := by
          rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
          have hαu : 0 < α u₀ := hαpos' u₀ hu₀
          have hmul : t * α u₀ = ξ u₀ := by
            rw [← hu₀t]
            exact div_mul_cancel₀ _ (ne_of_gt hαu)
          rw [hmul, sub_self]
        have hyγ₀ : x - t • v ∈ PointedCone.hull ℝ (s \ {u₀}) := by
          rw [mem_hull_set]
          refine ⟨ξ - t • α, ?_, ?_, ?_⟩
          · intro w hw
            have hwne : (ξ - t • α) w ≠ 0 := Finsupp.mem_support_iff.mp hw
            rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hwne
            refine ⟨?_, ?_⟩
            · by_cases hξw : ξ w ≠ 0
              · exact hξsupp (Finsupp.mem_support_iff.mpr hξw)
              · have hαw : α w ≠ 0 := fun hα0 =>
                  hwne (by rw [not_ne_iff.mp hξw, hα0]; simp)
                exact (hαsupp (Finsupp.mem_support_iff.mpr hαw)).1
            · rw [Set.mem_singleton_iff]
              intro hwu
              subst hwu
              apply hwne
              simpa [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] using hcoord₀
          · intro w
            rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
            by_cases hαw : α w = 0
            · rw [hαw, mul_zero, sub_zero]
              exact hξpos w
            · have hwI : w ∈ s ∩ (σ : Set V) :=
                hαsupp (Finsupp.mem_support_iff.mpr hαw)
              have hle := ht_le w hwI
              linarith
          · have h2 : (Finsupp.linearCombination ℝ id) (ξ - t • α) = x - t • v := by
              rw [map_sub, map_smul]
              simp only [Finsupp.linearCombination_apply, id_eq]
              rw [hξsum, hαsum]
            simpa [Finsupp.linearCombination_apply] using h2
        have hfaceγ₀ : (PointedCone.hull ℝ (s \ {u₀})).IsFaceOf τ := by
          rw [← hτeq]
          exact isFaceOf_hull_of_subset hsli Set.sdiff_subset
        have hσγ₀ : ¬ σ ≤ PointedCone.hull ℝ (s \ {u₀}) := by
          intro hle
          have hu₀σ : u₀ ∈ σ := by
            have h1 : u₀ ∈ PointedCone.hull ℝ (s ∩ (σ : Set V)) := subset_hull hu₀
            rwa [← hσeq] at h1
          have hu₀γ₀ : u₀ ∈ PointedCone.hull ℝ (s \ {u₀}) := hle hu₀σ
          obtain ⟨d, hdsupp, -, hdsum⟩ := mem_hull_set.mp hu₀γ₀
          have hsingle : Finsupp.single u₀ (1 : ℝ) = d := by
            apply eq_of_sum_eq_of_linearIndepOn hsli
            · intro w hw
              have hwne : (Finsupp.single u₀ (1 : ℝ)) w ≠ 0 :=
                Finsupp.mem_support_iff.mp hw
              have hwu : w = u₀ := by
                by_contra hne
                apply hwne
                rw [Finsupp.single_apply, if_neg (Ne.symm hne)]
              subst hwu
              exact hu₀.1
            · exact fun w hw => (hdsupp hw).1
            · rw [hdsum, Finsupp.sum_single_index (by simp), one_smul]
          have hdu : d u₀ = 0 := Finsupp.notMem_support_iff.mp
            fun hw => (hdsupp hw).2 (Set.mem_singleton_iff.mpr rfl)
          have hcoord := congrFun (congrArg DFunLike.coe hsingle) u₀
          rw [Finsupp.single_eq_same, hdu] at hcoord
          exact one_ne_zero hcoord
        have hκ'mem : (PointedCone.hull ℝ (s \ {u₀}) ⊔
            PointedCone.hull ℝ {v}) ∈ Φ'.cones := by
          rw [hcones hv]
          apply Set.mem_union_right
          exact ⟨τ, hτΦ, hστ, _, hfaceγ₀, hσγ₀, rfl⟩
        apply Φ'.mem_support.mpr ⟨_, hκ'mem, ?_⟩
        have hle1 : PointedCone.hull ℝ (s \ {u₀}) ≤ PointedCone.hull ℝ (s \ {u₀}) ⊔
            PointedCone.hull ℝ {v} := le_sup_left
        have h1 : x - t • v ∈ PointedCone.hull ℝ (s \ {u₀}) ⊔
            PointedCone.hull ℝ {v} :=
          hle1 hyγ₀
        have hle2 : PointedCone.hull ℝ {v} ≤ PointedCone.hull ℝ (s \ {u₀}) ⊔
            PointedCone.hull ℝ {v} := le_sup_right
        have h2 : t • v ∈ PointedCone.hull ℝ (s \ {u₀}) ⊔
            PointedCone.hull ℝ {v} :=
          hle2 ((PointedCone.hull ℝ {v}).smul_mem ht_nonneg
            (subset_hull (Set.mem_singleton_iff.mpr rfl)))
        have h3 := add_mem h1 h2
        rwa [sub_add_cancel] at h3
      · apply Φ'.mem_support.mpr ⟨τ, ?_, hxτ⟩
        rw [hcones hv]
        exact Set.mem_union_left _ ⟨hτΦ, hστ⟩
  refine ⟨hsupp_eq, ?_⟩
  intro κ hκ
  rw [hcones hv] at hκ
  rcases hκ with ⟨hκΦ, -⟩ | ⟨τ, hτΦ, hστ, γ, hγface, hσγ, rfl⟩
  · exact hsim κ hκΦ
  · exact hnew_simp hτΦ hστ hγface hσγ

end HodgeAtoms
