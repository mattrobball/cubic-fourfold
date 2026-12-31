module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.vertinterp
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.stack_lift_single_cell.vertinterp
public import TauCeti.Analysis.Convex.RegionBetween
public import Mathlib.Topology.ContinuousOn

public section

open Set Topology Filter

namespace HodgeAtoms

lemma vertInterp_fst {E : Type*} (F G a b : E → ℝ) (p : E × ℝ) :
    (vertInterp F G a b p).1 = p.1 := by
  rfl

lemma vertInterp_snd_of_eq {E : Type*} (F G a b : E → ℝ) (p : E × ℝ)
    (h : a p.1 = b p.1) : (vertInterp F G a b p).2 = F p.1 := by
  simp [vertInterp, h]

lemma vertInterp_snd_of_ne {E : Type*} (F G a b : E → ℝ) (p : E × ℝ)
    (h : a p.1 ≠ b p.1) :
    (vertInterp F G a b p).2 =
      F p.1 + (p.2 - a p.1) / (b p.1 - a p.1) * (G p.1 - F p.1) := by
  simp [vertInterp, h]

/-- Vertical interpolation sends the closed band between `a, b` into the band between
`F, G`, when the two pairs collapse at exactly the same points of the base. -/
lemma vertInterp_mem_closedRegionBetween {E : Type*} {F G a b : E → ℝ}
    {σ : Set E} (hFG : ∀ x ∈ σ, F x ≤ G x)
    (hcoll : ∀ x ∈ σ, a x = b x ↔ F x = G x)
    {p : E × ℝ} (hp : p ∈ TauCeti.closedRegionBetween a b σ) :
    vertInterp F G a b p ∈ TauCeti.closedRegionBetween F G σ := by
  rw [TauCeti.mem_closedRegionBetween] at hp ⊢
  rw [vertInterp_fst]
  obtain ⟨hx, ht⟩ := hp
  refine ⟨hx, ?_⟩
  rw [mem_Icc] at ht ⊢
  by_cases h : a p.1 = b p.1
  · rw [vertInterp_snd_of_eq F G a b p h, (hcoll p.1 hx).mp h]
    exact ⟨le_rfl, le_rfl⟩
  · rw [vertInterp_snd_of_ne F G a b p h]
    have hab : a p.1 < b p.1 := lt_of_le_of_ne (le_trans ht.1 ht.2) h
    have hFGx := hFG p.1 hx
    have hs0 : 0 ≤ (p.2 - a p.1) / (b p.1 - a p.1) :=
      div_nonneg (by linarith) (by linarith)
    have hs1 : (p.2 - a p.1) / (b p.1 - a p.1) ≤ 1 := by
      rw [div_le_one (by linarith : (0:ℝ) < b p.1 - a p.1)]
      linarith [ht.2]
    constructor
    · have : 0 ≤ (p.2 - a p.1) / (b p.1 - a p.1) * (G p.1 - F p.1) :=
        mul_nonneg hs0 (by linarith)
      linarith
    · have hle : (p.2 - a p.1) / (b p.1 - a p.1) * (G p.1 - F p.1) ≤ G p.1 - F p.1 := by
        calc (p.2 - a p.1) / (b p.1 - a p.1) * (G p.1 - F p.1)
            ≤ 1 * (G p.1 - F p.1) :=
              mul_le_mul_of_nonneg_right hs1 (by linarith)
          _ = G p.1 - F p.1 := one_mul _
      linarith

/-- Vertical interpolation with the endpoint pairs exchanged undoes the first one on the
band, when the two pairs collapse at exactly the same points of the base. -/
lemma vertInterp_vertInterp {E : Type*} {F G a b : E → ℝ} {σ : Set E}
    (hFG : ∀ x ∈ σ, F x ≤ G x)
    (hcoll : ∀ x ∈ σ, a x = b x ↔ F x = G x)
    {p : E × ℝ} (hp : p ∈ TauCeti.closedRegionBetween a b σ) :
    vertInterp a b F G (vertInterp F G a b p) = p := by
  rw [TauCeti.mem_closedRegionBetween] at hp
  obtain ⟨hx, ht⟩ := hp
  rw [mem_Icc] at ht
  rw [Prod.ext_iff]
  refine ⟨rfl, ?_⟩
  by_cases h : a p.1 = b p.1
  · have hFGx : F p.1 = G p.1 := (hcoll p.1 hx).mp h
    have ht2 : p.2 = a p.1 := by have h2 := ht.2; rw [← h] at h2; exact le_antisymm h2 ht.1
    rw [vertInterp_snd_of_eq a b F G _ (by rw [vertInterp_fst]; exact hFGx),
      vertInterp_fst, ht2.symm]
  · have hab : a p.1 < b p.1 := lt_of_le_of_ne (le_trans ht.1 ht.2) h
    have hFGlt : F p.1 < G p.1 := by
      have hne : F p.1 ≠ G p.1 := fun he => h ((hcoll p.1 hx).mpr he)
      exact lt_of_le_of_ne (hFG p.1 hx) hne
    rw [vertInterp_snd_of_ne a b F G _ (by rw [vertInterp_fst]; exact ne_of_lt hFGlt),
      vertInterp_snd_of_ne F G a b p h, vertInterp_fst]
    have h1 : (b p.1 - a p.1) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    have h2 : (G p.1 - F p.1) ≠ 0 := sub_ne_zero.mpr (ne_of_gt hFGlt)
    field_simp
    ring

/-- Vertical interpolation is continuous on the closed band when the heights are
continuous on the base and the two pairs collapse simultaneously. -/
lemma continuousOn_vertInterp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F G a b : E → ℝ} {σ : Set E}
    (hF : ContinuousOn F σ) (hG : ContinuousOn G σ)
    (ha : ContinuousOn a σ) (hb : ContinuousOn b σ)
    (hFG : ∀ x ∈ σ, F x ≤ G x)
    (hcoll : ∀ x ∈ σ, a x = b x ↔ F x = G x) :
    ContinuousOn (vertInterp F G a b) (TauCeti.closedRegionBetween a b σ) := by
  have hsnd : ContinuousOn (fun p : E × ℝ => (vertInterp F G a b p).2)
      (TauCeti.closedRegionBetween a b σ) := by
    intro p0 hp0
    obtain ⟨hx0, -⟩ := TauCeti.mem_closedRegionBetween.mp hp0
    have key : ∀ {H : E → ℝ}, ContinuousOn H σ →
        ContinuousWithinAt (fun p : E × ℝ => H p.1)
          (TauCeti.closedRegionBetween a b σ) p0 := by
      intro H hH
      exact Tendsto.comp (hH p0.1 hx0) (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        Prod.fst ((continuous_fst.tendsto p0).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun p hp =>
          (TauCeti.mem_closedRegionBetween.mp hp).1))
    by_cases h : a p0.1 = b p0.1
    · have hFGx : F p0.1 = G p0.1 := (hcoll p0.1 hx0).mp h
      have hFpi : Tendsto (fun p : E × ℝ => F p.1)
          (𝓝[TauCeti.closedRegionBetween a b σ] p0) (𝓝 (F p0.1)) := key hF
      have hGpi : Tendsto (fun p : E × ℝ => G p.1)
          (𝓝[TauCeti.closedRegionBetween a b σ] p0) (𝓝 (F p0.1)) := by
        rw [hFGx]; exact key hG
      have htend : Tendsto (fun p : E × ℝ => (vertInterp F G a b p).2)
          (𝓝[TauCeti.closedRegionBetween a b σ] p0) (𝓝 (F p0.1)) := by
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hFpi hGpi
        · exact eventually_nhdsWithin_of_forall fun p hp =>
            (mem_Icc.mp (TauCeti.mem_closedRegionBetween.mp
              (vertInterp_mem_closedRegionBetween hFG hcoll hp)).2).1
        · exact eventually_nhdsWithin_of_forall fun p hp =>
            (mem_Icc.mp (TauCeti.mem_closedRegionBetween.mp
              (vertInterp_mem_closedRegionBetween hFG hcoll hp)).2).2
      show Tendsto (fun p : E × ℝ => (vertInterp F G a b p).2)
        (𝓝[TauCeti.closedRegionBetween a b σ] p0) (𝓝 ((vertInterp F G a b p0).2))
      rw [vertInterp_snd_of_eq F G a b p0 h]
      exact htend
    · have hform : ContinuousWithinAt
          (fun p : E × ℝ => F p.1 + (p.2 - a p.1) / (b p.1 - a p.1) * (G p.1 - F p.1))
          (TauCeti.closedRegionBetween a b σ) p0 := by
        apply ContinuousWithinAt.add (key hF)
        apply ContinuousWithinAt.mul
        · apply ContinuousWithinAt.div
          · exact continuousWithinAt_snd.sub (key ha)
          · exact (key hb).sub (key ha)
          · exact sub_ne_zero.mpr (Ne.symm h)
        · exact (key hG).sub (key hF)
      have hlim : Tendsto (fun p : E × ℝ => b p.1 - a p.1)
          (𝓝[TauCeti.closedRegionBetween a b σ] p0) (𝓝 (b p0.1 - a p0.1)) :=
        (key hb).sub (key ha)
      have hev : (fun p : E × ℝ => (vertInterp F G a b p).2) =ᶠ[𝓝[TauCeti.closedRegionBetween a b σ] p0]
          (fun p : E × ℝ => F p.1 + (p.2 - a p.1) / (b p.1 - a p.1) * (G p.1 - F p.1)) :=
        (hlim.eventually_ne (sub_ne_zero.mpr (Ne.symm h))).mono fun p hp =>
          vertInterp_snd_of_ne F G a b p (Ne.symm (sub_ne_zero.mp hp))
      show Tendsto (fun p : E × ℝ => (vertInterp F G a b p).2)
        (𝓝[TauCeti.closedRegionBetween a b σ] p0) (𝓝 ((vertInterp F G a b p0).2))
      rw [vertInterp_snd_of_ne F G a b p0 h]
      exact Tendsto.congr' hev.symm hform
  exact (continuousOn_fst.prodMk hsnd).congr fun p _ => Prod.ext_iff.mpr ⟨rfl, rfl⟩

/-- Vertical interpolation at a point depends on the four heights only through their
values at the base point. -/
lemma vertInterp_congr {E : Type*} {F G a b F' G' a' b' : E → ℝ} (p : E × ℝ)
    (hF : F p.1 = F' p.1) (hG : G p.1 = G' p.1) (ha : a p.1 = a' p.1)
    (hb : b p.1 = b' p.1) : vertInterp F G a b p = vertInterp F' G' a' b' p := by
  show (p.1, if a p.1 = b p.1 then F p.1
      else F p.1 + (p.2 - a p.1) / (b p.1 - a p.1) * (G p.1 - F p.1)) =
    (p.1, if a' p.1 = b' p.1 then F' p.1
      else F' p.1 + (p.2 - a' p.1) / (b' p.1 - a' p.1) * (G' p.1 - F' p.1))
  rw [ha, hb, hF, hG]


end HodgeAtoms
