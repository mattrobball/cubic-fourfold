module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_ordering_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.complex_weak_factorization.ordering_step_refinement.star_side
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.star_boundary_structure

/-!
# Points of a cobordism near an interior point of a cone

Let `b` be a point of a cone `s` of a cobordism, in no proper face of `s`, which can be moved up
and down inside the support. Then for every direction `d` in the orthant some cone having `s` as a
face contains `b + ε • (d, 0)` for some `ε > 0`.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric Filter Topology ConeComplex.Cobordism

universe u

variable {K : ConeComplex.{u}} {B : K.Cobordism} {c : K.Cell} {z t : ℝ}
  {κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}

/-- The cones of a cobordism are closed. -/
private theorem isClosed_of_mem_cobordism_fan (hκ : κ ∈ (B.fan c).cones) :
    IsClosed (κ : Set ((K.rays c → ℝ) × ℝ)) := by
  obtain ⟨S, hS, -, rfl⟩ := B.isSimplicial c κ hκ
  exact closed_hull_aux B c S hS

/-- The projections of the cones of a cobordism are closed. -/
private theorem isClosed_map_fst_of_mem_cobordism_fan (hκ : κ ∈ (B.fan c).cones) :
    IsClosed ((κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
      Set (K.rays c → ℝ)) := by
  obtain ⟨S, hS, -, hSκ⟩ := B.isSimplicial c κ hκ
  have h1 := closed_hull_aux B c
    ((fun v : (K.rays c → ℝ) × ℝ => (v.1, (0 : ℝ))) '' S) (hS.image _)
  have h3 : PointedCone.hull ℝ ((fun v : (K.rays c → ℝ) × ℝ => (v.1, (0 : ℝ))) '' S) =
      (κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)).map (LinearMap.inl ℝ (K.rays c → ℝ) ℝ) := by
    rw [← hSκ]
    simp only [PointedCone.map, PointedCone.hull, Submodule.map_span, Set.image_image]
    rfl
  have h2 : ((κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) : PointedCone ℝ (K.rays c → ℝ)) :
      Set (K.rays c → ℝ)) = (fun x : K.rays c → ℝ => (x, (0 : ℝ))) ⁻¹'
        (PointedCone.hull ℝ ((fun v : (K.rays c → ℝ) × ℝ => (v.1, (0 : ℝ))) '' S) :
          Set ((K.rays c → ℝ) × ℝ)) := by
    ext x
    rw [Set.mem_preimage, h3]
    constructor
    · intro hx; exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      have h4 : y = x := congrArg Prod.fst hyx
      exact h4 ▸ hy
  rw [h2]
  exact h1.preimage (by fun_prop)

private theorem add_smul_vert (y : (K.rays c → ℝ) × ℝ) (t z : ℝ) :
    y + t • ((0 : K.rays c → ℝ), z) = (y.1, y.2 + t * z) := by
  ext <;> simp

private theorem nonneg_of_mem_cobordism_support {y : (K.rays c → ℝ) × ℝ} (hy : y ∈ (B.fan c).support) :
    0 ≤ y.1 := by
  have h : y.1 ∈ Prod.fst '' (B.fan c).support := ⟨y, hy, rfl⟩
  rw [B.image_support c] at h
  exact (PointedCone.mem_positive _ _).1 h

/-- The fibres of the support of a cobordism are convex. -/
private theorem cobordism_fibre_mem {v : K.rays c → ℝ} {a b : ℝ} (ha : (v, a) ∈ (B.fan c).support)
    (hb : (v, b) ∈ (B.fan c).support) (hat : a ≤ t) (htb : t ≤ b) :
    (v, t) ∈ (B.fan c).support := by
  obtain ⟨A, C, -, h⟩ := B.fiber_segment c v (nonneg_of_mem_cobordism_support ha)
  have ha' : a ∈ Set.Icc A C := by rw [← h]; exact ha
  have hb' : b ∈ Set.Icc A C := by rw [← h]; exact hb
  have ht' : t ∈ {t : ℝ | (v, t) ∈ (B.fan c).support} := by
    rw [h]; exact ⟨ha'.1.trans hat, htb.trans hb'.2⟩
  exact ht'

private theorem cobordism_add_smul_mem {y : (K.rays c → ℝ) × ℝ} (hy : y ∈ (B.fan c).support)
    (h : y + t • ((0 : K.rays c → ℝ), z) ∈ (B.fan c).support) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ t) :
    y + ε • ((0 : K.rays c → ℝ), z) ∈ (B.fan c).support := by
  rw [add_smul_vert] at h ⊢
  have hy' : (y.1, y.2) ∈ (B.fan c).support := hy
  rcases le_total 0 z with hz | hz
  · exact cobordism_fibre_mem hy' h (by nlinarith [mul_nonneg h0 hz])
      (by nlinarith [mul_le_mul_of_nonneg_right h1 hz])
  · exact cobordism_fibre_mem h hy' (by nlinarith [mul_le_mul_of_nonpos_right h1 hz])
      (by nlinarith [mul_nonpos_of_nonneg_of_nonpos h0 hz])

/-- A point of an upper (or lower) boundary cone of a cobordism is the end of its fibre. -/
private theorem not_mem_support_beyond (hz : z = 1 ∨ z = -1)
    (hκ : κ ∈ fanBoundaryCones (B.fan c) (0, z)) {y : (K.rays c → ℝ) × ℝ} (hy : y ∈ κ)
    (ht : 0 < t) : y + t • ((0 : K.rays c → ℝ), z) ∉ (B.fan c).support := by
  intro hmem
  obtain ⟨κ', hκ'κ, hyκ', hrel⟩ := exists_face_isRelInt hy
  have hκ' : κ' ∈ fanBoundaryCones (B.fan c) (0, z) := by
    rcases hz with rfl | rfl
    · exact B.upper_mem_of_isFaceOf c κ hκ κ' hκ'κ
    · exact B.lower_mem_of_isFaceOf c κ hκ κ' hκ'κ
  obtain ⟨hκ'Φ, p, hp, hprel, hev⟩ := mem_fanBoundaryCones.1 hκ'
  have hyΦ : y ∈ (B.fan c).support := (Fan.mem_support _).2 ⟨κ', hκ'Φ, hyκ'⟩
  have hfreq : ∃ᶠ ε : ℝ in 𝓝[>] 0,
      ∃ η ∈ (B.fan c).cones, y + ε • ((0 : K.rays c → ℝ), z) ∈ η := by
    refine Eventually.frequently ?_
    filter_upwards [Ioc_mem_nhdsGT ht] with ε hε
    exact (Fan.mem_support _).1 (cobordism_add_smul_mem hyΦ hmem hε.1.le hε.2)
  obtain ⟨η, hη, hyη, hf⟩ := exists_cone_mem_near _ (B.fan c).finite_cones
    (fun κ hκ => isClosed_of_mem_cobordism_fan hκ) hfreq
  obtain ⟨μ, hμη, hμ⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
  have hμ0 : 0 < μ := hμ
  have hface := isFaceOf_of_isRelInt_mem hκ'Φ hη hyκ' hrel hyη
  obtain ⟨θ, hθ, hpθ⟩ := exists_sub_smul_mem hp hprel hyκ'
  have hev2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, p + ε • ((0 : K.rays c → ℝ), z) ∈ (B.fan c).support := by
    filter_upwards [Ioc_mem_nhdsGT (mul_pos hθ hμ0)] with ε hε
    have hq : 0 ≤ ε / μ := div_nonneg hε.1.le hμ0.le
    have h2 := hpθ (ε / μ) hq ((div_le_iff₀ hμ0).2 hε.2)
    have h3 : p + ε • ((0 : K.rays c → ℝ), z) =
        (p - (ε / μ) • y) + (ε / μ) • (y + μ • ((0 : K.rays c → ℝ), z)) := by
      rw [smul_add, smul_smul, div_mul_cancel₀ _ hμ0.ne']; abel
    refine (Fan.mem_support _).2 ⟨η, hη, ?_⟩
    rw [h3]
    exact η.add_mem (hface.le h2) (η.smul_mem hq hμη)
  obtain ⟨ε, h4, h5⟩ := (hev.and hev2).exists
  exact h4 h5

/-- The projections of the upper (or lower) boundary cones cover the orthant. -/
private theorem exists_boundary_cone_over (hz : z = 1 ∨ z = -1) {v : K.rays c → ℝ} (hv : 0 ≤ v) :
    ∃ κ ∈ fanBoundaryCones (B.fan c) (0, z), v ∈ κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ) := by
  rcases hz with rfl | rfl
  · have h1 : v ∈ (B.upper.fan c).support := by
      rw [B.upper.support_eq c]; exact (PointedCone.mem_positive _ _).2 hv
    obtain ⟨δ, hδ, hvδ⟩ := (Fan.mem_support _).1 h1
    rw [B.upper_cones c] at hδ
    obtain ⟨κ, hκ, rfl⟩ := hδ
    exact ⟨κ, hκ, hvδ⟩
  · have h1 : v ∈ (B.lower.fan c).support := by
      rw [B.lower.support_eq c]; exact (PointedCone.mem_positive _ _).2 hv
    obtain ⟨δ, hδ, hvδ⟩ := (Fan.mem_support _).1 h1
    rw [B.lower_cones c] at hδ
    obtain ⟨κ, hκ, rfl⟩ := hδ
    exact ⟨κ, hκ, hvδ⟩

/-- If `b` can be moved in the vertical direction `z` inside the support, the nearby fibres have
points on that side of the height of `b`. -/
private theorem eventually_exists_height (hz : z = 1 ∨ z = -1) {b : (K.rays c → ℝ) × ℝ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hb : b + ε₀ • ((0 : K.rays c → ℝ), z) ∈ (B.fan c).support)
    {d : K.rays c → ℝ} (hd : 0 ≤ d) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ h : ℝ, 0 ≤ z * (h - b.2) ∧ (b.1 + ε • d, h) ∈ (B.fan c).support := by
  have hzz : z * z = 1 := by rcases hz with rfl | rfl <;> norm_num
  have hb1 : 0 ≤ b.1 := by
    have h := nonneg_of_mem_cobordism_support hb
    rwa [add_smul_vert] at h
  have hsub : ∀ κ ∈ fanBoundaryCones (B.fan c) (0, z), κ ∈ (B.fan c).cones :=
    fun κ h => (mem_fanBoundaryCones.1 h).1
  have hfreq : ∃ᶠ ε : ℝ in 𝓝[>] 0, ∃ δ ∈ (fun κ : PointedCone ℝ ((K.rays c → ℝ) × ℝ) =>
      κ.map (LinearMap.fst ℝ (K.rays c → ℝ) ℝ)) '' fanBoundaryCones (B.fan c) (0, z),
      b.1 + ε • d ∈ δ := by
    refine Eventually.frequently ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    obtain ⟨κ, hκ, hv⟩ := exists_boundary_cone_over (B := B) hz
      (add_nonneg hb1 (smul_nonneg hε0.le hd))
    exact ⟨_, ⟨κ, hκ, rfl⟩, hv⟩
  obtain ⟨_, ⟨κ, hκ, rfl⟩, hq, hf⟩ := exists_cone_mem_near _
    (((B.fan c).finite_cones.subset hsub).image _)
    (by rintro _ ⟨κ, hκ, rfl⟩; exact isClosed_map_fst_of_mem_cobordism_fan (hsub κ hκ)) hfreq
  obtain ⟨ε₁, hq1, hε₁⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
  have hε1 : 0 < ε₁ := hε₁
  obtain ⟨y, hy, hyq⟩ := PointedCone.mem_map.1 hq
  obtain ⟨y', hy', hyq'⟩ := PointedCone.mem_map.1 hq1
  have hyq : y.1 = b.1 := hyq
  have hyq' : y'.1 = b.1 + ε₁ • d := hyq'
  have hy2 : ε₀ ≤ z * (y.2 - b.2) := by
    by_contra hcon
    refine not_mem_support_beyond hz hκ hy (t := ε₀ - z * (y.2 - b.2)) (by linarith) ?_
    rw [add_smul_vert] at hb ⊢
    have h1 : y.2 + (ε₀ - z * (y.2 - b.2)) * z = b.2 + ε₀ * z := by
      linear_combination (b.2 - y.2) * hzz
    rw [h1, hyq]; exact hb
  set D : ℝ := |y'.2 - y.2| with hD
  have hD0 : 0 ≤ D := abs_nonneg _
  have hDz : -D ≤ z * (y'.2 - y.2) := by
    rcases hz with rfl | rfl
    · rw [one_mul]; exact neg_abs_le _
    · linarith [le_abs_self (y'.2 - y.2)]
  have hpos : 0 < ε₁ * min 1 (ε₀ / (D + 1)) :=
    mul_pos hε1 (lt_min one_pos (div_pos hε₀ (by linarith)))
  filter_upwards [Ioc_mem_nhdsGT hpos] with ε hε
  set l : ℝ := ε / ε₁ with hl
  have hl0 : 0 ≤ l := div_nonneg hε.1.le hε1.le
  have hlm : l ≤ min 1 (ε₀ / (D + 1)) := by
    rw [hl, div_le_iff₀ hε1, mul_comm]; exact hε.2
  have hl1 : l ≤ 1 := hlm.trans (min_le_left _ _)
  have hl2 : l * (D + 1) ≤ ε₀ := (le_div_iff₀ (by linarith)).1 (hlm.trans (min_le_right _ _))
  refine ⟨y.2 + l * (y'.2 - y.2), ?_, ?_⟩
  · have h1 : l * -D ≤ l * (z * (y'.2 - y.2)) := mul_le_mul_of_nonneg_left hDz hl0
    nlinarith
  · refine (Fan.mem_support _).2 ⟨κ, hsub κ hκ, ?_⟩
    have h2 : (b.1 + ε • d, y.2 + l * (y'.2 - y.2)) = (1 - l) • y + l • y' := by
      refine Prod.ext ?_ ?_
      · have h3 : ε = l * ε₁ := (div_mul_cancel₀ _ hε1.ne').symm
        simp only [Prod.fst_add, Prod.smul_fst]
        rw [hyq, hyq', h3]
        module
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; ring
    rw [h2]
    exact κ.add_mem (κ.smul_mem (by linarith : (0 : ℝ) ≤ 1 - l) hy) (κ.smul_mem hl0 hy')

/-- Near an interior point of a cone `s` that can be moved up and down, the support is covered by
cones having `s` as a face. -/
theorem exists_star_point (hz : z = 1 ∨ z = -1) {s : PointedCone ℝ ((K.rays c → ℝ) × ℝ)}
    (hs : s ∈ (B.fan c).cones) {b : (K.rays c → ℝ) × ℝ} (hbs : b ∈ s)
    (hrel : ∀ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ), τ.IsFaceOf s → τ ≠ s → b ∉ τ)
    (h1 : b + (1 : ℝ) • ((0 : K.rays c → ℝ), z) ∈ (B.fan c).support)
    (h2 : b + (1 : ℝ) • ((0 : K.rays c → ℝ), -z) ∈ (B.fan c).support)
    {d : K.rays c → ℝ} (hd : 0 ≤ d) :
    ∃ η ∈ (B.fan c).cones, s.IsFaceOf η ∧ ∃ ε : ℝ, 0 < ε ∧ b + ε • (d, (0 : ℝ)) ∈ η := by
  have hz' : -z = 1 ∨ -z = -1 := by rcases hz with rfl | rfl <;> simp
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, b + ε • (d, (0 : ℝ)) ∈ (B.fan c).support := by
    filter_upwards [eventually_exists_height hz one_pos h1 hd,
      eventually_exists_height hz' one_pos h2 hd] with ε h3 h4
    obtain ⟨h, h5, h6⟩ := h3
    obtain ⟨h', h7, h8⟩ := h4
    have h9 : b + ε • (d, (0 : ℝ)) = (b.1 + ε • d, b.2) := by ext <;> simp
    rw [h9]
    rcases hz with rfl | rfl
    · exact cobordism_fibre_mem h8 h6 (by linarith) (by linarith)
    · exact cobordism_fibre_mem h6 h8 (by linarith) (by linarith)
  obtain ⟨η, hη, hbη, hf⟩ := exists_cone_mem_near _ (B.fan c).finite_cones
    (fun κ hκ => isClosed_of_mem_cobordism_fan hκ)
    (hev.mono fun ε h => (Fan.mem_support _).1 h).frequently
  obtain ⟨ε, h3, hε⟩ := (hf.and_eventually self_mem_nhdsWithin).exists
  exact ⟨η, hη, isFaceOf_of_isRelInt_mem hs hη hbs hrel hbη, ε, hε, h3⟩

end HodgeAtoms
